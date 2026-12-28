//! Static authentication for the private path compiler's same-image
//! machine catalog. It does not execute instructions, introduce syscall
//! behavior, or change any other model's instruction set.
use super::{Image,STACK_TOP,closed_stream_fixture::fixed_fixture_symbols,err};
use iced_x86::{Decoder,DecoderOptions,FlowControl,Mnemonic,OpKind};
use std::collections::{BTreeMap,BTreeSet};

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum PathImageMachineOrigin { Startup,Driver,Runtime,Ordinary }
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct PathImageMachineRange {
    pub name:String,
    pub start:u64,
    pub end:u64,
    pub global:bool,
    pub origin:PathImageMachineOrigin,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct PathImageMachineCall {
    pub caller:String,
    pub callee:String,
    pub instruction:u64,
    pub return_to:u64,
    pub origin:PathImageMachineOrigin,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct PathImageMachinePlan {
    pub functions:Vec<PathImageMachineRange>,
    pub import_calls:Vec<PathImageMachineCall>,
    pub exit_pc:u64,
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct PathImageSyscallSite {pub function:String,pub pc:u64}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct PathImageTailTransfer {pub caller:String,pub callee:String,pub instruction:u64}

pub struct PathImageMachineCatalog {
    plan:PathImageMachinePlan,
    direct_calls:Vec<PathImageMachineCall>,
    runtime_syscalls:Vec<PathImageSyscallSite>,
    tail_transfers:Vec<PathImageTailTransfer>,
}

/// Only these actual exported runtime activations can issue the indicated
/// syscall numbers. The later CPU observer must authenticate the activation,
/// exact PC and actual argument/descriptor state; this is not a generic
/// syscall permission or a substitute for its independent ledger.
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum PathRuntimeEffectRole {
    BufferNew,BufferRelease,ReaderOpen,ReaderRead,ReaderClose,
    WriterCreate,WriterWrite,WriterClose,
}
impl PathRuntimeEffectRole {
    pub fn from_export(name:&str)->Option<Self>{
        Some(match name{
            "rable_buffer_new"=>Self::BufferNew,
            "rable_buffer_release"=>Self::BufferRelease,
            "rable_file_open_readonly"=>Self::ReaderOpen,
            "rable_file_read_into"=>Self::ReaderRead,
            "rable_file_close"=>Self::ReaderClose,
            "rable_file_create_new"=>Self::WriterCreate,
            "rable_file_write_from"=>Self::WriterWrite,
            "rable_file_writer_close"=>Self::WriterClose,
            _=>return None,
        })
    }
    pub const fn allows(self,number:u64)->bool{
        match self {
            Self::BufferNew=>matches!(number,9|11), // existing mmap/null cleanup
            Self::BufferRelease=>number==11,
            Self::ReaderOpen|Self::WriterCreate=>matches!(number,257|332|138|3),
            Self::ReaderRead=>number==0,
            Self::ReaderClose|Self::WriterClose=>number==3,
            Self::WriterWrite=>number==1,
        }
    }
}

impl PathImageMachineCatalog {
    pub fn plan(&self)->&PathImageMachinePlan{&self.plan}
    pub fn direct_calls(&self)->&[PathImageMachineCall]{&self.direct_calls}
    pub fn runtime_syscalls(&self)->&[PathImageSyscallSite]{&self.runtime_syscalls}
    pub fn tail_transfers(&self)->&[PathImageTailTransfer]{&self.tail_transfers}
    /// The caller still must independently verify the live call activation
    /// and exact kernel protocol; PC and role are necessary, not sufficient.
    pub fn runtime_site_allows(&self,pc:u64,active_export:&str,number:u64)->bool{
        self.runtime_syscalls.iter().any(|s|s.pc==pc)
            && PathRuntimeEffectRole::from_export(active_export).is_some_and(|role|role.allows(number))
    }
}
const GLOBALS:[(&str,PathImageMachineOrigin);20]=[
    ("_start",PathImageMachineOrigin::Startup),
    ("rable_path_pair_handoff",PathImageMachineOrigin::Driver),
    ("rable_mini_path_prepare",PathImageMachineOrigin::Ordinary),
    ("rable_mini_path_word_at",PathImageMachineOrigin::Ordinary),
    ("rable_buffer_new",PathImageMachineOrigin::Runtime),
    ("rable_buffer_grow",PathImageMachineOrigin::Runtime),
    ("rable_buffer_push",PathImageMachineOrigin::Runtime),
    ("rable_buffer_read",PathImageMachineOrigin::Runtime),
    ("rable_buffer_write",PathImageMachineOrigin::Runtime),
    ("rable_buffer_len",PathImageMachineOrigin::Runtime),
    ("rable_buffer_cap",PathImageMachineOrigin::Runtime),
    ("rable_buffer_release",PathImageMachineOrigin::Runtime),
    ("rable_file_path_valid",PathImageMachineOrigin::Runtime),
    ("rable_path_pair_validate",PathImageMachineOrigin::Runtime),
    ("rable_file_open_readonly",PathImageMachineOrigin::Runtime),
    ("rable_file_read_into",PathImageMachineOrigin::Runtime),
    ("rable_file_close",PathImageMachineOrigin::Runtime),
    ("rable_file_create_new",PathImageMachineOrigin::Runtime),
    ("rable_file_write_from",PathImageMachineOrigin::Runtime),
    ("rable_file_writer_close",PathImageMachineOrigin::Runtime),
];
const DRIVER_IMPORTS:[&str;15]=[
    "rable_buffer_new","rable_buffer_push","rable_buffer_read","rable_buffer_len","rable_buffer_release",
    "rable_file_path_valid","rable_path_pair_validate","rable_file_open_readonly","rable_file_read_into","rable_file_close",
    "rable_file_create_new","rable_file_write_from","rable_file_writer_close","rable_mini_path_prepare","rable_mini_path_word_at",
];

/// Authenticate exact actual linked symbols and instruction boundaries.
/// No host filesystem, descriptors, path lookup or syscall execution.
/// Reject indirect control transfers and cross-origin tail calls rather
/// than silently widening a legacy model. Internal direct branches and
/// calls are retained for the separate runtime observer.
#[doc(hidden)]
pub fn authenticate_path_image_machine_catalog(bytes:&[u8],plan:&PathImageMachinePlan)->Result<PathImageMachineCatalog,String>{
    if bytes.len()>16*1024*1024 || plan.functions.len()>1024 || plan.import_calls.len()>4096{
        return err("private path machine catalog budget exceeded");
    }
    let image=Image::new(bytes,None)?;
    let mut by_start=BTreeMap::new();
    let mut names=BTreeSet::new();
    let mut ranges=plan.functions.iter().collect::<Vec<_>>();
    ranges.sort_by_key(|r|r.start);
    let mut total=0u64;
    let mut global=BTreeSet::new();
    for (i,r) in ranges.iter().enumerate(){
        if r.name.is_empty() || r.name.len()>1024 || r.name.as_bytes().contains(&0)
            || r.start>=r.end || r.end>=STACK_TOP || i>0&&ranges[i-1].end>r.start
            || !names.insert(r.name.as_str()) || by_start.insert(r.start,*r).is_some(){
            return err("invalid/overlapping private path range");
        }
        total=total.checked_add(r.end-r.start).ok_or("path range extent overflow")?;
        if total>8*1024*1024{return err("path code byte budget exceeded");}
        let mut name=r.name.as_bytes().to_vec();
        name.push(0);
        let [actual]=fixed_fixture_symbols(bytes,[(&name[..],if r.global{0x12}else{2})])?;
        if actual!=(r.start,r.end){return err("actual private path symbol range differs");}
        if r.global {
            if !GLOBALS.contains(&(r.name.as_str(),r.origin)) || !global.insert(r.name.as_str()){
                return err("unexpected path global symbol role");
            }
        }else if r.origin==PathImageMachineOrigin::Startup && r.name!="rable_path_pair_scan" {
            return err("unexpected startup local symbol");
        }else if r.origin==PathImageMachineOrigin::Ordinary && !r.name.starts_with("rable_fn_"){
            return err("unexpected ordinary local symbol");
        }
    }
    if global.len()!=GLOBALS.len() || !names.contains("rable_path_pair_scan")
        || by_start.get(&image.entry).is_none_or(|r|r.name!="_start") {
        return err("private path global/entry inventory differs");
    }
    let mut direct_calls=vec![];
    let mut imports=vec![];
    let mut runtime_syscalls=vec![];
    let mut tail_transfers=vec![];
    let mut exit_count=0;
    for r in ranges{
        let text=image.code.iter().find_map(|s|{
            let lo=usize::try_from(r.start.checked_sub(s.addr)?).ok()?;
            let hi=usize::try_from(r.end.checked_sub(s.addr)?).ok()?;
            s.data.get(lo..hi)
        }).ok_or("path function outside actual executable bytes")?;
        let mut decoder=Decoder::with_ip(64,text,r.start,DecoderOptions::NONE);
        while decoder.can_decode(){
            let i=decoder.decode();
            if i.is_invalid() || i.next_ip()>r.end{return err("invalid instruction inside exact path range");}
            if i.mnemonic()==Mnemonic::Syscall {
                match r.origin {
                    PathImageMachineOrigin::Startup if r.name=="_start"&&i.ip()==plan.exit_pc=>exit_count+=1,
                    PathImageMachineOrigin::Runtime=>runtime_syscalls.push(PathImageSyscallSite{function:r.name.clone(),pc:i.ip()}),
                    _=>return err("syscall outside exact startup/runtime catalog"),
                }
                continue;
            }
            match i.flow_control(){
                FlowControl::Call=>{
                    if i.op0_kind()!=OpKind::NearBranch64{return err("private path call is not direct");}
                    let target=by_start.get(&i.near_branch_target()).ok_or("path call target is not exact function entry")?;
                    let call=PathImageMachineCall{caller:r.name.clone(),callee:target.name.clone(),instruction:i.ip(),return_to:i.next_ip(),origin:r.origin};
                    if target.origin!=r.origin{
                        if !(r.origin==PathImageMachineOrigin::Startup&&r.name=="_start"&&target.name=="rable_path_pair_handoff"
                            || r.origin==PathImageMachineOrigin::Driver&&DRIVER_IMPORTS.contains(&target.name.as_str())){
                            return err("unexpected cross-origin path call");
                        }
                        imports.push(call.clone());
                    }
                    direct_calls.push(call);
                }
                FlowControl::IndirectCall|FlowControl::IndirectBranch=>return err("private path indirect control transfer is unsupported"),
                FlowControl::UnconditionalBranch|FlowControl::ConditionalBranch=>{
                    if i.op0_kind()!=OpKind::NearBranch64{return err("private path non-near branch unsupported");}
                    let target=i.near_branch_target();
                    if target<r.start||target>=r.end {
                        let dest=by_start.get(&target).ok_or("path branch outside exact functions")?;
                        if i.flow_control()!=FlowControl::UnconditionalBranch || dest.origin!=r.origin{
                            return err("private path cross-role conditional/tail transfer refused");
                        }
                        tail_transfers.push(PathImageTailTransfer{caller:r.name.clone(),callee:dest.name.clone(),instruction:i.ip()});
                    }
                }
                _=>{}
            }
        }
        if decoder.ip()!=r.end{return err("path symbol does not end at instruction boundary");}
    }
    imports.sort_by_key(|c|c.instruction);
    let mut expected=plan.import_calls.clone();
    expected.sort_by_key(|c|c.instruction);
    let driver:BTreeSet<_>=imports.iter().filter(|c|c.origin==PathImageMachineOrigin::Driver).map(|c|c.callee.as_str()).collect();
    if exit_count!=1 || imports!=expected || driver!=DRIVER_IMPORTS.into()
        || imports.iter().filter(|c|c.origin==PathImageMachineOrigin::Startup).count()!=1{
        return err("actual path call/exit inventory differs");
    }
    Ok(PathImageMachineCatalog{plan:plan.clone(),direct_calls,runtime_syscalls,tail_transfers})
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn path_syscall_roles_do_not_authorize_unrelated_operations(){
        assert_eq!(PathRuntimeEffectRole::from_export("rable_buffer_grow"),None);
        assert_eq!(PathRuntimeEffectRole::from_export("rable_path_pair_validate"),None);
        assert!(PathRuntimeEffectRole::WriterCreate.allows(257));
        assert!(!PathRuntimeEffectRole::WriterCreate.allows(1));
        assert!(PathRuntimeEffectRole::WriterWrite.allows(1));
        assert!(!PathRuntimeEffectRole::WriterWrite.allows(0));
        assert!(PathRuntimeEffectRole::ReaderRead.allows(0));
        assert!(!PathRuntimeEffectRole::ReaderOpen.allows(1));
        assert!(PathRuntimeEffectRole::BufferNew.allows(9));
        assert!(!PathRuntimeEffectRole::BufferRelease.allows(9));
    }
}
