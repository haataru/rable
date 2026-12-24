import Lean
import LinearCertificateModel

/-! Independent evidence replay model, reusing the original mathematical
weighted inequality lemma. Exact query traversal/normalization, artifact
decoding, machine arithmetic and Rust admission are not formalized. -/
namespace PortableProofModel

open RableLinearModel

inductive ScalarSort where
  | integer | boolean
  deriving DecidableEq, Repr

inductive Scalar where
  | int (v : Int)
  | bool (v : Bool)
  deriving DecidableEq, Repr

def canonical : ScalarSort → Scalar → Prop
  | .integer, .int v => -(2^127 : Int) ≤ v ∧ v < 2^127
  | .boolean, .bool _ => True
  | _, _ => False

structure Decl where
  name : String
  sort : ScalarSort
  deriving DecidableEq, Repr

structure Binding where
  name : String
  value : Scalar
  deriving DecidableEq, Repr

def complete : List Decl → List Binding → Prop
  | [], [] => True
  | d :: ds, b :: bs => b.name = d.name ∧ canonical d.sort b.value ∧ complete ds bs
  | _, _ => False

theorem complete_lengths {ds bs} (h : complete ds bs) : ds.length = bs.length := by
  induction ds generalizing bs with
  | nil => cases bs <;> simp_all [complete]
  | cons d ds ih =>
    cases bs with
    | nil => simp [complete] at h
    | cons b bs =>
      have ht := ih h.2.2
      simp [ht]

theorem complete_names {ds bs} (h : complete ds bs) :
    ds.map Decl.name = bs.map Binding.name := by
  induction ds generalizing bs with
  | nil => cases bs <;> simp_all [complete]
  | cons d ds ih =>
    cases bs with
    | nil => simp [complete] at h
    | cons b bs =>
      have ht := ih h.2.2
      simp [h.1, ht]

theorem complete_head_type {d ds b bs} (h : complete (d::ds) (b::bs)) :
    canonical d.sort b.value := h.2.1

theorem complete_missing {d ds} : ¬ complete (d::ds) [] := by simp [complete]
theorem complete_extra {b bs} : ¬ complete [] (b::bs) := by simp [complete]

theorem bool_not_encoded_as_int (n : Int) : ¬ canonical .boolean (.int n) := by
  simp [canonical]

theorem int_not_encoded_as_bool (b : Bool) : ¬ canonical .integer (.bool b) := by
  simp [canonical]

theorem int_bound_exact :
    canonical .integer (.int (2^127 - 1)) ∧
    canonical .integer (.int (-(2^127))) ∧
    ¬ canonical .integer (.int (2^127)) := by
  have hp : (0 : Int) < 2 ^ 127 := Int.pow_pos (by decide)
  simp only [canonical]
  omega

def orderedNames (ds : List Decl) : Prop :=
  (ds.map Decl.name).Pairwise (· < ·)

theorem complete_ordered_binding_names {ds bs} (hd : orderedNames ds)
    (h : complete ds bs) : (bs.map Binding.name).Pairwise (· < ·) := by
  rw [← complete_names h]
  exact hd

theorem wrong_first_binding {d ds b bs} (h : b.name ≠ d.name) :
    ¬ complete (d::ds) (b::bs) := fun hc => h hc.1

structure Row where
  coeff : Nat → Int
  rhs : Int

def holdsRow (v : Nat → Int) (n : Nat) (r : Row) : Prop :=
  dot r.coeff v n ≤ r.rhs

def holdsBranch (v : Nat → Int) (n : Nat) (rows : List Row) : Prop :=
  ∀ r, r ∈ rows → holdsRow v n r

def holdsDNF (v : Nat → Int) (n : Nat) (branches : List (List Row)) : Prop :=
  ∃ branch, branch ∈ branches ∧ holdsBranch v n branch

abbrev Multiplier := Nat × Int

-- Only select rows from the actual query's normalized branch, indexed by
-- certificate evidence. The certificate cannot supply an independent row.
def selectRows (rows : List Row) : List Multiplier → Option (List WeightedRow)
  | [] => some []
  | (index, weight) :: rest => do
    if weight ≤ 0 then none else
      let row ← rows[index]?
      let selected ← selectRows rows rest
      some (⟨row.coeff, row.rhs, weight⟩ :: selected)

theorem selected_valid (v : Nat → Int) (n : Nat) (rows : List Row)
    (h : holdsBranch v n rows) {multipliers selected}
    (hs : selectRows rows multipliers = some selected) :
    Valid v n selected := by
  induction multipliers generalizing selected with
  | nil =>
    simp [selectRows] at hs
    subst selected
    trivial
  | cons m rest ih =>
    rcases m with ⟨index, weight⟩
    simp only [selectRows] at hs
    split at hs
    · contradiction
    · rename_i hw
      cases hr : rows[index]? with
      | none => simp [hr] at hs
      | some row =>
        cases ht : selectRows rows rest with
        | none => simp [hr, ht] at hs
        | some tail =>
          simp [hr, ht] at hs
          subst selected
          exact ⟨by change 0 ≤ weight; omega, h row (List.mem_of_getElem? hr), ih ht⟩

theorem negative_multiplier_reject (rows : List Row) (i : Nat)
    (w : Int) (rest : List Multiplier) (h : w ≤ 0) :
    selectRows rows ((i,w)::rest) = none := by simp [selectRows, h]

theorem missing_row_reject (rows : List Row) (i : Nat) (w : Int)
    (rest : List Multiplier) (h : rows[i]? = none) :
    selectRows rows ((i,w)::rest) = none := by
  simp only [selectRows]
  split <;> simp [h]

def certifiesBranch (n : Nat) (rows : List Row) (cert : List Multiplier) : Prop :=
  cert.Pairwise (fun a b => a.1 < b.1) ∧
    ∃ selected, selectRows rows cert = some selected ∧
      (∀ i, i < n → sumCoeff selected i = 0) ∧ sumRhs selected < 0

theorem branch_certificate_sound {n rows cert}
    (h : certifiesBranch n rows cert) (v : Nat → Int) :
    ¬ holdsBranch v n rows := by
  intro hv
  obtain ⟨_, selected, hs, hc, hn⟩ := h
  exact weighted_contradiction v n selected hc hn (selected_valid v n rows hv hs)

theorem empty_branch_certificate_reject (n : Nat) (rows : List Row) :
    ¬ certifiesBranch n rows [] := by
  intro ⟨_, selected, hs, _, hn⟩
  simp [selectRows] at hs
  subst selected
  simp [sumRhs] at hn

-- Branch certificates must align with every normalized branch, exactly
-- once. Empty DNF is UNSAT without needing any per-branch certificate.
def completeCertificates (n : Nat) : List (List Row) → List (List Multiplier) → Prop
  | [], [] => True
  | rows :: rest, cert :: cs =>
    certifiesBranch n rows cert ∧ completeCertificates n rest cs
  | _, _ => False

theorem certificate_count {n branches cs} (h : completeCertificates n branches cs) :
    branches.length = cs.length := by
  induction branches generalizing cs with
  | nil => cases cs <;> simp_all [completeCertificates]
  | cons rows rest ih =>
    cases cs with
    | nil => simp [completeCertificates] at h
    | cons c cs => simp [ih h.2]

theorem complete_certificates_sound {n branches cs}
    (hc : completeCertificates n branches cs) (v : Nat → Int) :
    ¬ holdsDNF v n branches := by
  intro ⟨branch, hb, hv⟩
  induction branches generalizing cs with
  | nil => simp at hb
  | cons rows rest ih =>
    cases cs with
    | nil => simp [completeCertificates] at hc
    | cons c cs =>
      rcases List.mem_cons.mp hb with rfl | hr
      · exact branch_certificate_sound hc.1 v hv
      · exact ih hc.2 hr

theorem empty_dnf_is_unsat (v : Nat → Int) (n : Nat) :
    ¬ holdsDNF v n [] := complete_certificates_sound (n := n) (branches := []) (cs := []) (by trivial) v

theorem certificate_missing_branch {n rows rest} :
    ¬ completeCertificates n (rows::rest) [] := by simp [completeCertificates]

theorem certificate_extra_branch {n c cs} :
    ¬ completeCertificates n [] (c::cs) := by simp [completeCertificates]

-- Identity includes every freshly generated query metadata field and its
-- exact original byte/string content. No normalization or hash assumption.
structure Identity where
  id : Nat
  function : String
  obligation : String
  text : String
  deriving DecidableEq, Repr

inductive Tag where
  | sat | unsat
  deriving DecidableEq, Repr

inductive Evidence where
  | sat (model : List Binding)
  | unsat (certificates : List (List Multiplier))

def tag : Evidence → Tag
  | .sat _ => .sat
  | .unsat _ => .unsat

structure Query where
  identity : Identity
  declarations : List Decl
  supported : Bool
  expected : Tag
  satisfies : List Binding → Prop
  dimensions : Nat
  branches : List (List Row)

structure Record where
  identity : Identity
  evidence : Evidence

def satValid (q : Query) (model : List Binding) : Prop :=
  orderedNames q.declarations ∧ complete q.declarations model ∧ q.satisfies model

def evidenceValid (q : Query) : Evidence → Prop
  | .sat model => satValid q model
  | .unsat certificates => completeCertificates q.dimensions q.branches certificates

def validRecord (q : Query) (r : Record) : Prop :=
  q.supported = true ∧ r.identity = q.identity ∧
    tag r.evidence = q.expected ∧ evidenceValid q r.evidence

theorem sat_evidence_sound {q r model} (h : validRecord q r)
    (he : r.evidence = .sat model) :
    complete q.declarations model ∧ q.satisfies model := by
  have hv := h.2.2.2
  rw [he] at hv
  exact hv.2

-- The normalization implication is an explicit assumption: every satisfying
-- typed query assignment must satisfy a normalized branch. No proof of the
-- SMT translator or the source-derived VC generator is claimed.
theorem unsat_evidence_sound {q r cert}
    (h : validRecord q r) (he : r.evidence = .unsat cert)
    (normalize : ∀ model, satValid q model →
      ∃ v, holdsDNF v q.dimensions q.branches) :
    ¬ ∃ model, satValid q model := by
  intro ⟨model, hm⟩
  obtain ⟨v, hv⟩ := normalize model hm
  have hc := h.2.2.2
  rw [he] at hc
  exact complete_certificates_sound hc v hv

theorem unsupported_reject {q r} (h : q.supported = false) :
    ¬ validRecord q r := by
  intro hv
  exact Bool.noConfusion (h.symm.trans hv.1)

theorem stale_query_reject {q r} (h : r.identity.text ≠ q.identity.text) :
    ¬ validRecord q r := by
  intro hv
  exact h (congrArg Identity.text hv.2.1)

theorem wrong_label_reject {q r}
    (h : r.identity.obligation ≠ q.identity.obligation) : ¬ validRecord q r := by
  intro hv
  exact h (congrArg Identity.obligation hv.2.1)

theorem wrong_result_kind_reject {q r} (h : tag r.evidence ≠ q.expected) :
    ¬ validRecord q r := fun hv => h hv.2.2.1

def replayRecords : List Query → List Record → Prop
  | [], [] => True
  | q :: qs, r :: rs => validRecord q r ∧ replayRecords qs rs
  | _, _ => False

abbrev Bytes := List UInt8
structure Envelope where
  program : Bytes
  records : List Record

def replay (fresh : Bytes) (queries : List Query) (artifact : Envelope) : Prop :=
  artifact.program = fresh ∧ replayRecords queries artifact.records

theorem exact_program {fresh queries artifact} (h : replay fresh queries artifact) :
    artifact.program = fresh := h.1

theorem stale_program_reject {fresh queries artifact} (h : artifact.program ≠ fresh) :
    ¬ replay fresh queries artifact := fun hr => h hr.1

theorem exact_record_count {qs rs} (h : replayRecords qs rs) :
    qs.length = rs.length := by
  induction qs generalizing rs with
  | nil => cases rs <;> simp_all [replayRecords]
  | cons q qs ih =>
    cases rs with
    | nil => simp [replayRecords] at h
    | cons r rs => simp [ih h.2]

theorem exact_query_order {qs rs} (h : replayRecords qs rs) :
    qs.map Query.identity = rs.map Record.identity := by
  induction qs generalizing rs with
  | nil => cases rs <;> simp_all [replayRecords]
  | cons q qs ih =>
    cases rs with
    | nil => simp [replayRecords] at h
    | cons r rs => simp [h.1.2.1, ih h.2]

theorem each_record_checked {qs rs} (h : replayRecords qs rs) {i : Nat} {q : Query} {r : Record}
    (hq : qs[i]? = some q) (hr : rs[i]? = some r) : validRecord q r := by
  induction qs generalizing rs i with
  | nil => simp at hq
  | cons first qs ih =>
    cases rs with
    | nil => simp at hr
    | cons firstRecord rs =>
      cases i with
      | zero =>
        simp at hq hr
        subst q r
        exact h.1
      | succ i =>
        simp only [List.getElem?_cons_succ] at hq hr
        exact ih h.2 hq hr

theorem missing_record_reject {qs rs} (h : rs.length < qs.length) :
    ¬ replayRecords qs rs := fun hr => Nat.ne_of_lt h (exact_record_count hr).symm

theorem extra_record_reject {qs rs} (h : qs.length < rs.length) :
    ¬ replayRecords qs rs := fun hr => Nat.ne_of_lt h (exact_record_count hr)

theorem reordered_query_reject {qs rs}
    (h : qs.map Query.identity ≠ rs.map Record.identity) :
    ¬ replayRecords qs rs := fun hr => h (exact_query_order hr)

theorem no_admission_after_unsupported {qs : List Query} {rs : List Record} {i : Nat} {q : Query} {r : Record}
    (hq : qs[i]? = some q) (hr : rs[i]? = some r) (hu : q.supported = false) :
    ¬ replayRecords qs rs := fun h => unsupported_reject hu (each_record_checked h hq hr)

end PortableProofModel
#print axioms PortableProofModel.complete_lengths
#print axioms PortableProofModel.complete_names
#print axioms PortableProofModel.complete_head_type
#print axioms PortableProofModel.complete_missing
#print axioms PortableProofModel.complete_extra
#print axioms PortableProofModel.bool_not_encoded_as_int
#print axioms PortableProofModel.int_not_encoded_as_bool
#print axioms PortableProofModel.int_bound_exact
#print axioms PortableProofModel.complete_ordered_binding_names
#print axioms PortableProofModel.wrong_first_binding
#print axioms PortableProofModel.selected_valid
#print axioms PortableProofModel.negative_multiplier_reject
#print axioms PortableProofModel.missing_row_reject
#print axioms PortableProofModel.branch_certificate_sound
#print axioms PortableProofModel.empty_branch_certificate_reject
#print axioms PortableProofModel.certificate_count
#print axioms PortableProofModel.complete_certificates_sound
#print axioms PortableProofModel.empty_dnf_is_unsat
#print axioms PortableProofModel.certificate_missing_branch
#print axioms PortableProofModel.certificate_extra_branch
#print axioms PortableProofModel.sat_evidence_sound
#print axioms PortableProofModel.unsat_evidence_sound
#print axioms PortableProofModel.unsupported_reject
#print axioms PortableProofModel.stale_query_reject
#print axioms PortableProofModel.wrong_label_reject
#print axioms PortableProofModel.wrong_result_kind_reject
#print axioms PortableProofModel.exact_program
#print axioms PortableProofModel.stale_program_reject
#print axioms PortableProofModel.exact_record_count
#print axioms PortableProofModel.exact_query_order
#print axioms PortableProofModel.each_record_checked
#print axioms PortableProofModel.missing_record_reject
#print axioms PortableProofModel.extra_record_reject
#print axioms PortableProofModel.reordered_query_reject
#print axioms PortableProofModel.no_admission_after_unsupported
