import ReadonlyFileModel
import Utf8OwnerModel

/-! Composition of the independent logical file and UTF-8 models.
This is a finite ordinary-return application relation, not an
implementation of the source checker or a filesystem specification.
-/
namespace FileValidatorModel
open ReadonlyFileModel

def pathId : BufferId := ⟨0⟩
def mainId : BufferId := ⟨1⟩
def probeId : BufferId := ⟨2⟩

def bytes (cap : Nat) (p : List Byte) : Buffer :=
  {kind := .bytes, capacity := cap, contents := p}

def strict (p : List Byte) : Bool := Utf8OwnerModel.valid (p.map Fin.val)

def pathValidApp (p : List Byte) : Bool :=
  pathValid (bytes p.length p) && strict p

inductive Primary where
  | valid
  | invalidUtf8
  | readError
  | openError
  | tooLong
  | allocationDenied
  | invalidPath
  deriving DecidableEq, Repr

def classify (p : List Byte) : Primary :=
  if strict p then .valid else .invalidUtf8

theorem classify_valid_iff (p : List Byte) :
    classify p = .valid ↔ Utf8OwnerModel.Grammar (p.map Fin.val) := by
  simp [classify,strict]
  exact ⟨Utf8OwnerModel.scanner_sound _,Utf8OwnerModel.grammar_complete _⟩

theorem classify_invalid_iff (p : List Byte) :
    classify p = .invalidUtf8 ↔ ¬ Utf8OwnerModel.Grammar (p.map Fin.val) := by
  simp [classify,strict]
  cases h : Utf8OwnerModel.valid (p.map Fin.val)
  · simp
    intro grammar
    have trueEq := Utf8OwnerModel.grammar_complete _ grammar
    rw [h] at trueEq
    contradiction
  · simp [Utf8OwnerModel.scanner_sound _ h]

def code : Primary → Nat
  | .valid => 0
  | .invalidUtf8 => 1
  | .readError => 2
  | .openError => 3
  | .tooLong => 4
  | .allocationDenied => 5
  | .invalidPath => 6

def exitCode (reason : Primary) (closed : Option Bool) : Nat :=
  if closed = some false then 7 else code reason

structure Report where
  primary : Primary
  closeStatus : Option Bool
  mainBytes : List Byte
  probeBytes : List Byte
  final : State
  allocated : List BufferId
  dropped : List BufferId

def Report.exit (r : Report) : Nat := exitCode r.primary r.closeStatus

def cleanup (s : State) (owners : List BufferId) : State :=
  match owners with
  | [] => s
  | id :: ids => cleanup {s with buffers := ReadonlyFileModel.set s.buffers id none} ids

theorem cleanup_files (s : State) (owners : List BufferId) :
    (cleanup s owners).files = s.files := by
  induction owners generalizing s with
  | nil => rfl
  | cons id ids ih => simp [cleanup,ih]

theorem cleanup_trace (s : State) (owners : List BufferId) :
    (cleanup s owners).trace = s.trace ∧ (cleanup s owners).requests = s.requests := by
  induction owners generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons id ids ih => exact ih _

theorem cleanup_absent (s : State) (owners : List BufferId) (id : BufferId)
    (absent : s.buffers id = none) : (cleanup s owners).buffers id = none := by
  induction owners generalizing s with
  | nil => exact absent
  | cons head tail ih =>
      apply ih
      change ReadonlyFileModel.set s.buffers head none id = none
      simp [ReadonlyFileModel.set,absent]

theorem cleanup_dropped (s : State) (owners : List BufferId) (id : BufferId)
    (member : id ∈ owners) : (cleanup s owners).buffers id = none := by
  induction owners generalizing s with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.mem_cons] at member
      rcases member with same | rest
      · exact cleanup_absent {s with buffers := ReadonlyFileModel.set s.buffers head none} tail id (by
          change ReadonlyFileModel.set s.buffers head none id = none
          rw [same,set_same])
      · exact ih _ rest

theorem cleanup_unchanged_peer (s : State) (owners : List BufferId)
    (id : BufferId) (absent : id ∉ owners) :
    (cleanup s owners).buffers id = s.buffers id := by
  induction owners generalizing s with
  | nil => rfl
  | cons x xs ih =>
      simp at absent
      simp [cleanup,ih _ absent.2,absent.1]

def start (p : List Byte) : State :=
  initial (ReadonlyFileModel.set (fun _ => none) pathId (some (bytes p.length p)))

def reserve (s : State) (id : BufferId) (cap : Nat) (allowed : Bool) : State :=
  {s with buffers := ReadonlyFileModel.set s.buffers id (some (bytes (if allowed then cap else 0) []))}

-- Invariant of the successful main data phase: exact prefix from
-- concatenation, exact main/probe capacity, live same file identity,
-- same peer file table and count bounded by initialized bytes.
structure Head (s : State) (id : FileId) (limit : Nat) (p : List Byte) (r : Nat) : Prop where
  fileLive : ∃ f, s.files id = some f
  main : s.buffers mainId = some (bytes limit p)
  probe : s.buffers probeId = some (bytes 1 [])
  lengthBound : p.length ≤ limit
  requests : s.requests = r
  countBound : r ≤ p.length

theorem main_probe_distinct : mainId ≠ probeId := by decide
theorem probe_main_distinct : probeId ≠ mainId := by decide

inductive Fill (id : FileId) (limit : Nat) :
    State → List Byte → Nat → State → List Byte → Nat → Prop where
  | stop (s p r) : Fill id limit s p r s p r
  | more {s p r mid out q pOut rOut}
      (guard : p.length < limit)
      (read : readInto s id mainId (limit-p.length) (.data q) = some mid)
      (tail : Fill id limit mid (p++q) (r+1) out pOut rOut) :
      Fill id limit s p r out pOut rOut

theorem main_data_step {s out : State} {id : FileId} {limit r : Nat} {p q : List Byte}
    (head : Head s id limit p r)
    (guard : p.length < limit)
    (read : readInto s id mainId (limit-p.length) (.data q) = some out) :
    Head out id limit (p++q) (r+1) ∧
    0 < q.length ∧ q.length ≤ limit-p.length ∧
    limit-(p++q).length < limit-p.length := by
  obtain ⟨b,hb,newB,positive,qBound,fit⟩ := read_data_exact _ _ _ _ _ _ read
  rw [head.main] at hb
  cases hb
  have count := read_requests _ _ _ _ _ _ read
  have nonzero : limit-p.length ≠ 0 := by omega
  have peer := read_buffer_peer _ _ _ _ _ probe_main_distinct _ _ read
  have rBound := head.countBound
  refine ⟨⟨read_live _ _ _ _ _ _ read, ?_, by rw [peer,head.probe], fit, ?_, ?_⟩,
    positive,qBound,?_ ⟩
  · exact newB
  · rw [count.1,head.requests,if_neg nonzero]
  · simp; omega
  · simp; omega

theorem fill_head {s out : State} {id : FileId} {limit r rOut : Nat}
    {p pOut : List Byte} (head : Head s id limit p r)
    (fill : Fill id limit s p r out pOut rOut) :
    Head out id limit pOut rOut := by
  induction fill with
  | stop => exact head
  | more guard read _ ih => exact ih (main_data_step head guard read).1

theorem fill_prefix {s out : State} {id : FileId} {limit r rOut : Nat}
    {p pOut : List Byte} (fill : Fill id limit s p r out pOut rOut) :
    ∃ suffix, pOut = p ++ suffix := by
  induction fill with
  | stop => exact ⟨[],by simp⟩
  | @more s p r mid out q pOut rOut guard read tail ih =>
      obtain ⟨suffix,eq⟩ := ih
      exact ⟨q++suffix,by simpa [List.append_assoc] using eq⟩

theorem fill_peer_file {s out : State} {id peer : FileId} {limit r rOut : Nat}
    {p pOut : List Byte} (different : peer ≠ id)
    (fill : Fill id limit s p r out pOut rOut) :
    out.files peer = s.files peer := by
  induction fill with
  | stop => rfl
  | more _ read _ ih => rw [ih,read_file_peer _ _ _ _ _ different _ _ read]

theorem fill_peer_buffer {s out : State} {id : FileId} {peer : BufferId}
    {limit r rOut : Nat} {p pOut : List Byte} (different : peer ≠ mainId)
    (fill : Fill id limit s p r out pOut rOut) :
    out.buffers peer = s.buffers peer := by
  induction fill with
  | stop => rfl
  | more _ read _ ih => rw [ih,read_buffer_peer _ _ _ _ _ different _ _ read]

-- A terminal event is either a positive request to the main owner
-- before it is full, or exactly one positive request into the separate
-- empty probe once the main owner is full. Only EOF invokes classify.
inductive Terminal (id : FileId) (limit : Nat) (s : State) (p : List Byte) :
    State → Primary → List Byte → Prop where
  | mainEof {out} (guard : p.length < limit)
      (read : readInto s id mainId (limit-p.length) .eof = some out) :
      Terminal id limit s p out (classify p) []
  | mainError {out} (guard : p.length < limit)
      (read : readInto s id mainId (limit-p.length) .error = some out) :
      Terminal id limit s p out .readError []
  | probeEof {out} (full : p.length = limit)
      (read : readInto s id probeId 1 .eof = some out) :
      Terminal id limit s p out (classify p) []
  | probeError {out} (full : p.length = limit)
      (read : readInto s id probeId 1 .error = some out) :
      Terminal id limit s p out .readError []
  | probeData {out q} (full : p.length = limit)
      (read : readInto s id probeId 1 (.data q) = some out) :
      Terminal id limit s p out .tooLong q

theorem terminal_main_exact {s out : State} {id : FileId} {limit r : Nat}
    {p q : List Byte} {reason : Primary} (head : Head s id limit p r)
    (terminal : Terminal id limit s p out reason q) :
    out.buffers mainId = some (bytes limit p) := by
  cases terminal with
  | mainEof _ read =>
      rw [read_nodata_frame _ _ _ _ _ _ (Or.inr (Or.inl rfl)) read,head.main]
  | mainError _ read =>
      rw [read_nodata_frame _ _ _ _ _ _ (Or.inr (Or.inr rfl)) read,head.main]
  | probeEof _ read =>
      rw [read_buffer_peer _ _ _ _ _ main_probe_distinct _ _ read,head.main]
  | probeError _ read =>
      rw [read_buffer_peer _ _ _ _ _ main_probe_distinct _ _ read,head.main]
  | probeData _ read =>
      rw [read_buffer_peer _ _ _ _ _ main_probe_distinct _ _ read,head.main]

theorem terminal_probe_exact {s out : State} {id : FileId} {limit r : Nat}
    {p q : List Byte} {reason : Primary} (head : Head s id limit p r)
    (terminal : Terminal id limit s p out reason q) :
    out.buffers probeId = some (bytes 1 q) ∧ q.length ≤ 1 := by
  cases terminal with
  | mainEof _ read =>
      exact ⟨by rw [read_buffer_peer _ _ _ _ _ probe_main_distinct _ _ read,head.probe],by simp⟩
  | mainError _ read =>
      exact ⟨by rw [read_buffer_peer _ _ _ _ _ probe_main_distinct _ _ read,head.probe],by simp⟩
  | probeEof _ read =>
      exact ⟨by rw [read_nodata_frame _ _ _ _ _ _ (Or.inr (Or.inl rfl)) read,head.probe],by simp⟩
  | probeError _ read =>
      exact ⟨by rw [read_nodata_frame _ _ _ _ _ _ (Or.inr (Or.inr rfl)) read,head.probe],by simp⟩
  | probeData _ read =>
      obtain ⟨b,hb,newB,_,bound,_⟩ := read_data_exact _ _ _ _ _ _ read
      rw [head.probe] at hb
      cases hb
      exact ⟨by simpa [bytes] using newB,bound⟩

theorem terminal_bound {s out : State} {id : FileId} {limit r : Nat}
    {p q : List Byte} {reason : Primary} (head : Head s id limit p r)
    (terminal : Terminal id limit s p out reason q) :
    out.requests = r+1 ∧ out.requests ≤ limit+1 := by
  have rBound := head.countBound
  have len := head.lengthBound
  have eq := head.requests
  have finish (req : Nat) (reply : Reply) (dest : BufferId) (nonzero : req ≠ 0)
      (read : readInto s id dest req reply = some out) :
      out.requests = r+1 ∧ out.requests ≤ limit+1 := by
    rw [(read_requests _ _ _ _ _ _ read).1,eq,if_neg nonzero]
    exact ⟨rfl,by omega⟩
  cases terminal with
  | mainEof guard read => exact finish _ _ _ (by omega) read
  | mainError guard read => exact finish _ _ _ (by omega) read
  | probeEof _ read => exact finish _ _ _ (by decide) read
  | probeError _ read => exact finish _ _ _ (by decide) read
  | probeData _ read => exact finish _ _ _ (by decide) read

theorem terminal_live {s out : State} {id : FileId} {limit : Nat}
    {p q : List Byte} {reason : Primary}
    (terminal : Terminal id limit s p out reason q) :
    ∃ f, out.files id = some f := by
  cases terminal <;> rename_i read <;> exact read_live _ _ _ _ _ _ read

theorem terminal_peer_file {s out : State} {id peer : FileId} {limit : Nat}
    {p q : List Byte} {reason : Primary} (different : peer ≠ id)
    (terminal : Terminal id limit s p out reason q) :
    out.files peer = s.files peer := by
  cases terminal <;> rename_i read <;> exact read_file_peer _ _ _ _ _ different _ _ read

theorem terminal_peer_buffer {s out : State} {id : FileId} {peer : BufferId} {limit : Nat}
    {p q : List Byte} {reason : Primary}
    (notMain : peer ≠ mainId) (notProbe : peer ≠ probeId)
    (terminal : Terminal id limit s p out reason q) :
    out.buffers peer = s.buffers peer := by
  cases terminal with
  | mainEof _ read => exact read_buffer_peer _ _ _ _ _ notMain _ _ read
  | mainError _ read => exact read_buffer_peer _ _ _ _ _ notMain _ _ read
  | probeEof _ read => exact read_buffer_peer _ _ _ _ _ notProbe _ _ read
  | probeError _ read => exact read_buffer_peer _ _ _ _ _ notProbe _ _ read
  | probeData _ read => exact read_buffer_peer _ _ _ _ _ notProbe _ _ read

theorem terminal_oversize {s out : State} {id : FileId} {limit r : Nat}
    {p q : List Byte} {reason : Primary} (_head : Head s id limit p r)
    (terminal : Terminal id limit s p out reason q) :
    reason = .tooLong ↔ p.length = limit ∧ q.length = 1 := by
  cases terminal with
  | mainEof _ _ => unfold classify; split <;> simp
  | mainError guard _ => simp
  | probeEof _ _ => unfold classify; split <;> simp
  | probeError _ _ => simp
  | probeData full read =>
      obtain ⟨_,_,_,pos,max,_⟩ := read_data_exact _ _ _ _ _ _ read
      exact ⟨fun _ => ⟨full,by omega⟩,fun _ => rfl⟩

-- Local application starts with one path allocation and no live files.
-- Every reserved owner is created even when its positive reserve fails;
-- a zero-sized main buffer needs no positive host reservation.
def fileId : FileId := ⟨0⟩

def openedState (path : List Byte) : State := openNew (start path) pathId

def mainState (path : List Byte) (limit : Nat) (ok : Bool) : State :=
  reserve (openedState path) mainId limit ok

def probeState (path : List Byte) (limit : Nat) (ok : Bool) : State :=
  reserve (mainState path limit true) probeId 1 ok

def preOpenReport (s : State) (reason : Primary) : Report :=
  {primary := reason, closeStatus := none, mainBytes := [], probeBytes := [], final := cleanup s [pathId], allocated := [pathId], dropped := [pathId]}

def finish (s : State) (owners : List BufferId) (status : Bool)
    (reason : Primary) (p q : List Byte) : Report :=
  {primary := reason, closeStatus := some status, mainBytes := p, probeBytes := q, final := cleanup (closed s fileId status) owners, allocated := owners, dropped := owners}

theorem start_open_valid (path : List Byte) (good : pathValidApp path = true) :
    openReadOnly (start path) pathId true = some (some fileId,openedState path) := by
  have predicate := good
  simp [pathValidApp] at predicate
  apply open_admitted_success _ _ (bytes path.length path)
  · simp [start,initial]
  · simp [storageValid,bytes]
  · exact predicate.1

theorem start_open_denial (path : List Byte) (good : pathValidApp path = true) :
    openReadOnly (start path) pathId false = some (none,denied (start path) pathId true) := by
  have predicate := good
  simp [pathValidApp] at predicate
  apply open_host_denial _ _ (bytes path.length path)
  · simp [start,initial]
  · simp [bytes]
  · exact predicate.1

theorem opened_live (path : List Byte) :
    (openedState path).files fileId = some ⟨some 0⟩ := by
  simp [openedState,openNew,start,initial,fileId]

theorem opened_only_file (path : List Byte) (peer : FileId) (different : peer ≠ fileId) :
    (openedState path).files peer = none := by
  simp [openedState,openNew,start,initial,fileId] at different ⊢
  exact set_other _ _ _ _ different

theorem prepare_head (path : List Byte) (limit : Nat) :
    Head (probeState path limit true) fileId limit [] 0 := by
  refine ⟨⟨⟨some 0⟩,opened_live path⟩,?_,?_,by simp, rfl,by simp⟩
  · simp [probeState,mainState,reserve,main_probe_distinct]
  · simp [probeState,reserve]

def controls (events : List Observation) : List Observation :=
  events.filter (fun event => match event with | .read .. => false | _ => true)

theorem read_control_frame {s out : State} {id : FileId} {dest : BufferId}
    {req : Nat} {reply : Reply} (read : readInto s id dest req reply = some out) :
    controls out.trace = controls s.trace := by
  rw [(read_requests _ _ _ _ _ _ read).2.1]
  simp [controls,List.filter_append]

theorem fill_control_frame {s out : State} {id : FileId} {limit r rOut : Nat}
    {p pOut : List Byte} (fill : Fill id limit s p r out pOut rOut) :
    controls out.trace = controls s.trace := by
  induction fill with
  | stop => rfl
  | more _ read _ ih => rw [ih,read_control_frame read]

theorem terminal_control_frame {s out : State} {id : FileId} {limit : Nat}
    {p q : List Byte} {reason : Primary}
    (terminal : Terminal id limit s p out reason q) :
    controls out.trace = controls s.trace := by
  cases terminal <;> rename_i read <;> exact read_control_frame read

theorem finish_controls (s : State) (owners : List BufferId) (status : Bool)
    (reason : Primary) (p q : List Byte) :
    controls (finish s owners status reason p q).final.trace =
      controls s.trace ++ [.closed fileId status] := by
  simp [finish,(cleanup_trace _ _).1,closed,controls,List.filter_append]

theorem finish_status (s : State) (owners : List BufferId) (status : Bool)
    (reason : Primary) (p q : List Byte) :
    (finish s owners status reason p q).exit = (if status then code reason else 7)
    ∧ (finish s owners status reason p q).primary = reason
    ∧ (finish s owners status reason p q).mainBytes = p
    ∧ (finish s owners status reason p q).probeBytes = q := by
  cases status <;> simp [finish,Report.exit,exitCode]

theorem finish_closes_live (s : State) (owners : List BufferId) (status : Bool)
    (reason : Primary) (p q : List Byte) (live : ∃ f, s.files fileId = some f) :
    ∃ mid, close s fileId status = some mid ∧ (finish s owners status reason p q).final = cleanup mid owners := by
  obtain ⟨f,hf⟩ := live
  exact ⟨closed s fileId status,close_admitted _ _ _ hf _,rfl⟩

theorem finish_no_file (s : State) (owners : List BufferId) (status : Bool)
    (reason : Primary) (p q : List Byte) (only : ∀ peer, peer ≠ fileId → s.files peer = none) :
    ∀ id, (finish s owners status reason p q).final.files id = none := by
  intro id
  change (cleanup (closed s fileId status) owners).files id = none
  rw [cleanup_files]
  by_cases same : id = fileId
  · simp [closed,same]
  · simp [closed,same,only id same]

theorem finish_no_buffer (s : State) (owners : List BufferId) (status : Bool)
    (reason : Primary) (p q : List Byte)
    (only : ∀ peer, peer ∉ owners → s.buffers peer = none) :
    ∀ id, (finish s owners status reason p q).final.buffers id = none := by
  intro id
  change (cleanup (closed s fileId status) owners).buffers id = none
  by_cases member : id ∈ owners
  · exact cleanup_dropped _ _ _ member
  · rw [cleanup_unchanged_peer _ _ _ member]
    exact only id member

def allOwners : List BufferId := [pathId,mainId,probeId]

theorem prepared_only_buffer (path : List Byte) (limit : Nat) (ok : Bool)
    (peer : BufferId) (outside : peer ∉ allOwners) :
    (probeState path limit ok).buffers peer = none := by
  simp [allOwners] at outside
  simp [probeState,mainState,reserve,openedState,openNew,start,initial,outside.1,outside.2.1,outside.2.2,ReadonlyFileModel.set]

theorem main_only_buffer (path : List Byte) (limit : Nat) (ok : Bool)
    (peer : BufferId) (outside : peer ∉ [pathId,mainId]) :
    (mainState path limit ok).buffers peer = none := by
  simp at outside
  simp [mainState,reserve,openedState,openNew,start,initial,outside.1,outside.2,ReadonlyFileModel.set]

theorem preopen_clean (path : List Byte) (s : State)
    (same : s.buffers = (start path).buffers) (nofile : s.files = fun _ => none)
    (reason : Primary) :
    (∀ id, (preOpenReport s reason).final.buffers id = none) ∧
    (∀ id, (preOpenReport s reason).final.files id = none) := by
  constructor
  · intro id
    change (cleanup s [pathId]).buffers id = none
    by_cases h : id = pathId
    · apply cleanup_dropped
      simp [h]
    · rw [cleanup_unchanged_peer _ _ _ (by simp [h]),same]
      simp [start,initial,h]
  · intro id
    simp [preOpenReport,cleanup_files,nofile]

-- Every normal application branch creates and discards exactly its
-- local allocations. No early exit has a fabricated open or read.
-- The main zero-capacity sentinel is a logically created owner, not a
-- positive allocation request.
inductive Application (path : List Byte) (limit : Nat) : Report → Prop where
  | invalid (bad : pathValidApp path = false) :
      Application path limit (preOpenReport (start path) .invalidPath)
  | openError (good : pathValidApp path = true) :
      Application path limit (preOpenReport (denied (start path) pathId true) .openError)
  | mainDenied (good : pathValidApp path = true) (positive : 0 < limit) (status : Bool) :
      Application path limit (finish (mainState path limit false) [pathId,mainId] status .allocationDenied [] [])
  | probeDenied (good : pathValidApp path = true) (status : Bool) :
      Application path limit (finish (probeState path limit false) allOwners status .allocationDenied [] [])
  | complete {head done r p q reason} (good : pathValidApp path = true) (status : Bool)
      (fill : Fill fileId limit (probeState path limit true) [] 0 head p r)
      (terminal : Terminal fileId limit head p done reason q) :
      Application path limit (finish done allOwners status reason p q)

theorem application_cleanup {path : List Byte} {limit : Nat} {report : Report}
    (app : Application path limit report) :
    (∀ id, report.final.files id = none) ∧
    (∀ id, report.final.buffers id = none) ∧
    report.allocated = report.dropped := by
  cases app with
  | invalid _ =>
      have h := preopen_clean path (start path) rfl rfl .invalidPath
      exact ⟨h.2,h.1,rfl⟩
  | openError _ =>
      have h := preopen_clean path (denied (start path) pathId true) rfl rfl .openError
      exact ⟨h.2,h.1,rfl⟩
  | mainDenied _ _ status =>
      exact ⟨finish_no_file _ _ _ _ _ _ (opened_only_file path),
        finish_no_buffer _ _ _ _ _ _ (main_only_buffer path limit false),rfl⟩
  | probeDenied _ status =>
      exact ⟨finish_no_file _ _ _ _ _ _ (opened_only_file path),
        finish_no_buffer _ _ _ _ _ _ (prepared_only_buffer path limit false),rfl⟩
  | complete good status fill terminal =>
      refine ⟨finish_no_file _ _ _ _ _ _ ?_,finish_no_buffer _ _ _ _ _ _ ?_,rfl⟩
      · intro peer neq
        rw [terminal_peer_file neq terminal,fill_peer_file neq fill]
        exact opened_only_file path peer neq
      · intro peer outside
        have notMain : peer ≠ mainId := by
          intro h
          apply outside
          simp [allOwners,h]
        have notProbe : peer ≠ probeId := by
          intro h
          apply outside
          simp [allOwners,h]
        rw [terminal_peer_buffer notMain notProbe terminal,fill_peer_buffer notMain fill]
        exact prepared_only_buffer path limit true peer outside

theorem application_controls {path : List Byte} {limit : Nat} {report : Report}
    (app : Application path limit report) :
    controls report.final.trace =
      match report.closeStatus with
      | none => if report.primary = .invalidPath then [] else [.denied pathId true]
      | some ok => [.opened pathId fileId,.closed fileId ok] := by
  cases app with
  | invalid _ => rfl
  | openError _ => rfl
  | mainDenied _ _ status => rfl
  | probeDenied _ status => rfl
  | complete _ status fill terminal =>
      rw [finish_controls,terminal_control_frame terminal,fill_control_frame fill]
      rfl

theorem application_preserves_primary {path : List Byte} {limit : Nat} {report : Report}
    (_app : Application path limit report) :
    report.exit = (if report.closeStatus = some false then 7 else code report.primary) := rfl

theorem application_read_bound {path : List Byte} {limit : Nat} {report : Report}
    (app : Application path limit report) : report.final.requests ≤ limit+1 := by
  cases app with
  | invalid _ => simp [preOpenReport,cleanup,start,initial]
  | openError _ => simp [preOpenReport,cleanup,denied,start,initial]
  | mainDenied _ _ _ => simp [finish,cleanup,closed,mainState,reserve,openedState,openNew,start,initial]
  | probeDenied _ _ => simp [finish,cleanup,closed,probeState,mainState,reserve,openedState,openNew,start,initial,allOwners]
  | complete _ _ fill terminal =>
      have head := fill_head (prepare_head path limit) fill
      have count := terminal_bound head terminal
      exact count.2

theorem application_early_no_reads {path : List Byte} {limit : Nat} {report : Report}
    (app : Application path limit report)
    (early : report.primary = .invalidPath ∨ report.primary = .openError ∨
      report.primary = .allocationDenied) :
    report.final.requests = 0 := by
  cases app with
  | invalid _ => rfl
  | openError _ => rfl
  | mainDenied _ _ _ => rfl
  | probeDenied _ _ => rfl
  | complete _ _ fill terminal =>
      cases terminal <;> simp [finish,classify] at early
      all_goals split at early <;> simp_all

theorem application_oversize {path : List Byte} {limit : Nat} {report : Report}
    (app : Application path limit report) :
    report.primary = .tooLong ↔ report.mainBytes.length = limit ∧ report.probeBytes.length = 1 := by
  cases app with
  | invalid _ => simp [preOpenReport]
  | openError _ => simp [preOpenReport]
  | mainDenied _ _ _ => simp [finish]
  | probeDenied _ _ => simp [finish]
  | complete _ _ fill terminal =>
      exact terminal_oversize (fill_head (prepare_head path limit) fill) terminal

theorem application_limit {path : List Byte} {limit : Nat} {report : Report}
    (app : Application path limit report) :
    report.mainBytes.length ≤ limit ∧ report.probeBytes.length ≤ 1 := by
  cases app with
  | invalid _ => simp [preOpenReport]
  | openError _ => simp [preOpenReport]
  | mainDenied _ _ _ => simp [finish]
  | probeDenied _ _ => simp [finish]
  | complete _ _ fill terminal =>
      have head := fill_head (prepare_head path limit) fill
      exact ⟨head.lengthBound,(terminal_probe_exact head terminal).2⟩

def projectedChunk : Observation → List Byte
  | .read _ dest _ (.data q) => if dest = mainId then q else []
  | _ => []

def mainProjection (events : List Observation) : List Byte :=
  events.flatMap projectedChunk

theorem fill_projection {s out : State} {id : FileId} {limit r rOut : Nat}
    {p pOut : List Byte} (projection : mainProjection s.trace = p)
    (fill : Fill id limit s p r out pOut rOut) :
    mainProjection out.trace = pOut := by
  induction fill with
  | stop => exact projection
  | more _ read _ ih =>
      apply ih
      rw [(read_requests _ _ _ _ _ _ read).2.1]
      unfold mainProjection at projection ⊢
      simp [projectedChunk,projection]

theorem terminal_projection {s out : State} {id : FileId} {limit : Nat}
    {p q : List Byte} {reason : Primary}
    (terminal : Terminal id limit s p out reason q) :
    mainProjection out.trace = mainProjection s.trace := by
  cases terminal <;> rename_i read <;>
    rw [(read_requests _ _ _ _ _ _ read).2.1] <;>
    simp [mainProjection,projectedChunk,probe_main_distinct]

theorem finish_projection (s : State) (owners : List BufferId) (status : Bool)
    (reason : Primary) (p q : List Byte) :
    mainProjection (finish s owners status reason p q).final.trace = mainProjection s.trace := by
  simp [finish,(cleanup_trace _ _).1,closed,mainProjection,projectedChunk]

theorem application_exact_prefix {path : List Byte} {limit : Nat} {report : Report}
    (app : Application path limit report) :
    mainProjection report.final.trace = report.mainBytes := by
  cases app with
  | invalid _ => rfl
  | openError _ => rfl
  | mainDenied _ _ _ => rfl
  | probeDenied _ _ => rfl
  | complete _ _ fill terminal =>
      rw [finish_projection,terminal_projection terminal,fill_projection rfl fill]
      rfl

def eofSeen (events : List Observation) : Bool :=
  events.any (fun event => match event with | .read _ _ _ .eof => true | _ => false)

theorem fill_eof_frame {s out : State} {id : FileId} {limit r rOut : Nat}
    {p pOut : List Byte} (fill : Fill id limit s p r out pOut rOut) :
    eofSeen out.trace = eofSeen s.trace := by
  induction fill with
  | stop => rfl
  | more _ read _ ih =>
      rw [ih,(read_requests _ _ _ _ _ _ read).2.1]
      simp [eofSeen]

theorem finish_eof_frame (s : State) (owners : List BufferId) (status : Bool)
    (reason : Primary) (p q : List Byte) :
    eofSeen (finish s owners status reason p q).final.trace = eofSeen s.trace := by
  simp [finish,(cleanup_trace _ _).1,closed,eofSeen]

theorem terminal_eof_classification {s out : State} {id : FileId} {limit : Nat}
    {p q : List Byte} {reason : Primary} (freshEof : eofSeen s.trace = false)
    (terminal : Terminal id limit s p out reason q) :
    (reason = .valid ↔ eofSeen out.trace = true ∧ Utf8OwnerModel.Grammar (p.map Fin.val)) ∧
    (reason = .invalidUtf8 ↔ eofSeen out.trace = true ∧ ¬ Utf8OwnerModel.Grammar (p.map Fin.val)) := by
  cases terminal with
  | mainEof _ read =>
      rw [(read_requests _ _ _ _ _ _ read).2.1]
      simp [eofSeen,classify_valid_iff,classify_invalid_iff]
  | probeEof _ read =>
      rw [(read_requests _ _ _ _ _ _ read).2.1]
      simp [eofSeen,classify_valid_iff,classify_invalid_iff]
  | mainError _ read =>
      rw [(read_requests _ _ _ _ _ _ read).2.1]
      simp [eofSeen] at freshEof
      simp [eofSeen,freshEof]
      constructor <;> intro x hx he <;> have hf := freshEof x hx <;> rw [he] at hf <;> contradiction
  | probeError _ read =>
      rw [(read_requests _ _ _ _ _ _ read).2.1]
      simp [eofSeen] at freshEof
      simp [eofSeen,freshEof]
      constructor <;> intro x hx he <;> have hf := freshEof x hx <;> rw [he] at hf <;> contradiction
  | probeData _ read =>
      rw [(read_requests _ _ _ _ _ _ read).2.1]
      simp [eofSeen] at freshEof
      simp [eofSeen,freshEof]
      constructor <;> intro x hx he <;> have hf := freshEof x hx <;> rw [he] at hf <;> contradiction

theorem application_eof_classification {path : List Byte} {limit : Nat} {report : Report}
    (app : Application path limit report) :
    (report.primary = .valid ↔ eofSeen report.final.trace = true ∧
      Utf8OwnerModel.Grammar (report.mainBytes.map Fin.val)) ∧
    (report.primary = .invalidUtf8 ↔ eofSeen report.final.trace = true ∧
      ¬ Utf8OwnerModel.Grammar (report.mainBytes.map Fin.val)) := by
  cases app with
  | invalid _ => simp [preOpenReport,eofSeen,cleanup,start,initial]
  | openError _ => simp [preOpenReport,eofSeen,cleanup,denied,start,initial]
  | mainDenied _ _ _ => simp [finish,eofSeen,cleanup,closed,mainState,reserve,openedState,openNew,start,initial]
  | probeDenied _ _ => simp [finish,eofSeen,cleanup,closed,probeState,mainState,reserve,openedState,openNew,start,initial,allOwners]
  | complete _ _ fill terminal =>
      rw [finish_eof_frame]
      exact terminal_eof_classification (by rw [fill_eof_frame fill]; rfl) terminal

theorem application_close_live {path : List Byte} {limit : Nat} {report : Report}
    (app : Application path limit report) (status : Bool)
    (attempt : report.closeStatus = some status) :
    ∃ s mid owners, (∃ f, s.files fileId = some f) ∧
      close s fileId status = some mid ∧ report.final = cleanup mid owners := by
  cases app with
  | invalid _ => simp [preOpenReport] at attempt
  | openError _ => simp [preOpenReport] at attempt
  | mainDenied _ _ ok =>
      simp [finish] at attempt
      subst ok
      have live : ∃ f, (mainState path limit false).files fileId = some f := ⟨_,opened_live path⟩
      obtain ⟨mid,hc,he⟩ := finish_closes_live _ _ _ _ _ _ live
      exact ⟨_,mid,_,live,hc,he⟩
  | probeDenied _ ok =>
      simp [finish] at attempt
      subst ok
      have live : ∃ f, (probeState path limit false).files fileId = some f := ⟨_,opened_live path⟩
      obtain ⟨mid,hc,he⟩ := finish_closes_live _ _ _ _ _ _ live
      exact ⟨_,mid,_,live,hc,he⟩
  | complete _ ok _ terminal =>
      simp [finish] at attempt
      subst ok
      have live := terminal_live terminal
      obtain ⟨mid,hc,he⟩ := finish_closes_live _ _ _ _ _ _ live
      exact ⟨_,mid,_,live,hc,he⟩

theorem application_profile_bound {path : List Byte} {limit : Nat} {report : Report}
    (app : Application path limit report) (profile : limit ≤ 4096) :
    report.final.requests ≤ 4097 := by
  have count := application_read_bound app
  omega

theorem application_unique_cleanup {path : List Byte} {limit : Nat} {report : Report}
    (app : Application path limit report) : report.allocated.Nodup ∧ report.dropped.Nodup := by
  cases app <;> simp only [preOpenReport,finish,allOwners] <;> decide

theorem application_close_precedence {path : List Byte} {limit : Nat} {report : Report}
    (app : Application path limit report) :
    report.exit = 7 ↔ report.closeStatus = some false := by
  rw [application_preserves_primary app]
  by_cases h : report.closeStatus = some false
  · simp [h]
  · cases report.primary <;> simp [h,code]

theorem prepared_probe_admitted (path : List Byte) (limit : Nat) (reply : Reply)
    (valid : validReply 1 reply) :
    readInto (probeState path limit true) fileId probeId 1 reply =
      some (readUpdated (probeState path limit true) fileId probeId ⟨some 0⟩ (bytes 1 []) 1 reply) := by
  exact read_admitted (probeState path limit true) fileId probeId ⟨some 0⟩ (bytes 1 [])
    (opened_live path) (prepare_head path limit).probe rfl (by simp [storageValid,bytes])
    1 (by decide) reply valid

theorem zero_limit_eof (path : List Byte) (good : pathValidApp path = true)
    (status : Bool) :
    ∃ report, Application path 0 report ∧ report.primary = .valid ∧
      report.final.requests = 1 ∧ report.mainBytes = [] ∧ report.probeBytes = [] ∧
      report.exit = (if status then 0 else 7) := by
  let s := probeState path 0 true
  let done := readUpdated s fileId probeId ⟨some 0⟩ (bytes 1 []) 1 .eof
  have read : readInto s fileId probeId 1 .eof = some done :=
    prepared_probe_admitted path 0 .eof (by decide)
  have valid : classify [] = .valid := by
    exact (classify_valid_iff []).2 Utf8OwnerModel.Grammar.empty
  have term : Terminal fileId 0 s [] done .valid [] := by
    rw [← valid]
    exact Terminal.probeEof rfl read
  let report := finish done allOwners status .valid [] []
  have app : Application path 0 report := Application.complete good status (Fill.stop s [] 0) term
  exact ⟨report,app,rfl,rfl,rfl,rfl,(finish_status done allOwners status .valid [] []).1⟩

theorem zero_limit_extra (path : List Byte) (good : pathValidApp path = true)
    (status : Bool) (byte : Byte) :
    ∃ report, Application path 0 report ∧ report.primary = .tooLong ∧
      report.final.requests = 1 ∧ report.mainBytes = [] ∧ report.probeBytes = [byte] ∧
      report.exit = (if status then 4 else 7) := by
  let s := probeState path 0 true
  let done := readUpdated s fileId probeId ⟨some 0⟩ (bytes 1 []) 1 (.data [byte])
  have read : readInto s fileId probeId 1 (.data [byte]) = some done :=
    prepared_probe_admitted path 0 (.data [byte]) (by simp [validReply])
  have term : Terminal fileId 0 s [] done .tooLong [byte] := Terminal.probeData rfl read
  let report := finish done allOwners status .tooLong [] [byte]
  have app : Application path 0 report := Application.complete good status (Fill.stop s [] 0) term
  exact ⟨report,app,rfl,rfl,rfl,rfl,(finish_status done allOwners status .tooLong [] [byte]).1⟩

#print axioms classify_valid_iff
#print axioms classify_invalid_iff
#print axioms cleanup_files
#print axioms cleanup_trace
#print axioms cleanup_absent
#print axioms cleanup_dropped
#print axioms cleanup_unchanged_peer
#print axioms main_probe_distinct
#print axioms probe_main_distinct
#print axioms main_data_step
#print axioms fill_head
#print axioms fill_prefix
#print axioms fill_peer_file
#print axioms fill_peer_buffer
#print axioms terminal_main_exact
#print axioms terminal_probe_exact
#print axioms terminal_bound
#print axioms terminal_live
#print axioms terminal_peer_file
#print axioms terminal_peer_buffer
#print axioms terminal_oversize
#print axioms start_open_valid
#print axioms start_open_denial
#print axioms opened_live
#print axioms opened_only_file
#print axioms prepare_head
#print axioms read_control_frame
#print axioms fill_control_frame
#print axioms terminal_control_frame
#print axioms finish_controls
#print axioms finish_status
#print axioms finish_closes_live
#print axioms finish_no_file
#print axioms finish_no_buffer
#print axioms prepared_only_buffer
#print axioms main_only_buffer
#print axioms preopen_clean
#print axioms application_cleanup
#print axioms application_controls
#print axioms application_preserves_primary
#print axioms application_read_bound
#print axioms application_early_no_reads
#print axioms application_oversize
#print axioms application_limit
#print axioms fill_projection
#print axioms terminal_projection
#print axioms finish_projection
#print axioms application_exact_prefix
#print axioms fill_eof_frame
#print axioms finish_eof_frame
#print axioms terminal_eof_classification
#print axioms application_eof_classification
#print axioms application_close_live

#print axioms application_profile_bound
#print axioms application_unique_cleanup
#print axioms application_close_precedence
#print axioms prepared_probe_admitted
#print axioms zero_limit_eof
#print axioms zero_limit_extra

end FileValidatorModel
