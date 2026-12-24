import Lean

/-! Independent model of hierarchical source names. The length prefix is an
    abstract natural-number token, not a proof of Rust's decimal rendering or
    source parser. Names are finite byte-token lists; a symbol is its entire
    lexical module path paired with its unqualified item name. -/
namespace SourceModuleModel

abbrev Name := List Nat
abbrev Path := List Name

structure Symbol where
  modulePath : Path
  item : Name
  deriving DecidableEq, Repr

def encode : Path → List Nat
  | [] => []
  | word :: words => word.length :: (word ++ encode words)

theorem framing_injective (a b : Path) (h : encode a = encode b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons word words => simp [encode] at h
  | cons word words ih =>
    cases b with
    | nil => simp [encode] at h
    | cons other rest =>
      have c := List.cons.inj h
      have split := List.append_inj c.2 c.1
      have tails := ih rest split.2
      simp [split.1, tails]

def components (s : Symbol) : Path := s.modulePath ++ [s.item]

theorem components_injective (a b : Symbol) (h : components a = components b) :
    a = b := by
  cases a with
  | mk ap ai =>
    cases b with
    | mk bp bi =>
      change ap ++ [ai] = bp ++ [bi] at h
      have lens := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at lens
      have parts := List.append_inj h (by omega)
      have items := (List.cons.inj parts.2).1
      cases parts.1
      cases items
      rfl

theorem framed_symbol_injective (a b : Symbol)
    (h : encode (components a) = encode (components b)) : a = b :=
  components_injective a b (framing_injective _ _ h)

-- Root names are preserved and generated child names use a distinct
-- namespace. The actual ASCII reserved prefix is a separate implementation
-- condition: the model uses distinct constructors rather than pretending a
-- token list itself is an escaped decimal string.
inductive Key where
  | root : Name → Key
  | mangled : List Nat → Key
  deriving DecidableEq, Repr

def key (s : Symbol) : Key :=
  if s.modulePath = [] then .root s.item else .mangled (encode (components s))

theorem key_injective (a b : Symbol) (h : key a = key b) : a = b := by
  by_cases ha : a.modulePath = []
  · by_cases hb : b.modulePath = []
    · have item : a.item = b.item := by simpa [key,ha,hb] using h
      cases a
      cases b
      simp_all
    · simp [key,ha,hb] at h
  · by_cases hb : b.modulePath = []
    · simp [key,ha,hb] at h
    · apply framed_symbol_injective a b
      simpa [key,ha,hb] using h

theorem same_item_different_modules (p q : Path) (n : Name) (h : p ≠ q) :
    key ⟨p,n⟩ ≠ key ⟨q,n⟩ := by
  intro e
  have same := key_injective ⟨p,n⟩ ⟨q,n⟩ e
  exact h (congrArg Symbol.modulePath same)

theorem root_child_disjoint (p : Path) (a b : Name) (nonroot : p ≠ []) :
    key ⟨[],a⟩ ≠ key ⟨p,b⟩ := by
  simp [key,nonroot]

-- Catalog entries include a resolved identity and visibility. Duplicates
-- are rejected before resolution, so a catalog is functional in its ID.
inductive ItemKind where | function | record | variantType
  deriving DecidableEq, Repr

structure Item where
  identity : Symbol
  public : Bool
  kind : ItemKind
  deriving DecidableEq, Repr

abbrev Catalog := List Item

def UniqueCatalog (c : Catalog) : Prop :=
  ∀ a b, a ∈ c → b ∈ c → a.identity = b.identity → a = b

def lookup (c : Catalog) (id : Symbol) : Option Item :=
  c.find? (fun x => decide (x.identity = id))

theorem lookup_sound (c : Catalog) (id : Symbol) (x : Item)
    (h : lookup c id = some x) : x ∈ c ∧ x.identity = id := by
  unfold lookup at h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some (p := fun (y : Item) => decide (y.identity = id)) h)⟩

theorem lookup_complete_unique (c : Catalog) (id : Symbol) (x : Item)
    (unique : UniqueCatalog c) (present : x ∈ c) (identity : x.identity = id) :
    lookup c id = some x := by
  cases h : lookup c id with
  | none =>
    have absent := List.find?_eq_none.mp h x present
    simp [identity] at absent
  | some y =>
    have yFacts := lookup_sound c id y h
    have same := unique y x yFacts.1 present (yFacts.2.trans identity.symm)
    simp [same]

theorem catalog_order_irrelevant (a b : Catalog) (id : Symbol)
    (uniqueA : UniqueCatalog a) (uniqueB : UniqueCatalog b)
    (perm : a.Perm b) : lookup a id = lookup b id := by
  cases h : lookup a id with
  | none =>
    cases k : lookup b id with
    | none => rfl
    | some x =>
      have found := lookup_sound b id x k
      have contrary := lookup_complete_unique a id x uniqueA
        (perm.mem_iff.mpr found.1) found.2
      rw [h] at contrary
      contradiction
  | some x =>
    have found := lookup_sound a id x h
    exact (lookup_complete_unique b id x uniqueB
      (perm.mem_iff.mp found.1) found.2).symm

def visible (requester : Path) (item : Item) : Bool :=
  decide (requester = item.identity.modulePath) || item.public

def resolveImport (c : Catalog) (requester : Path) (id : Symbol) : Option Item :=
  (lookup c id).filter (visible requester)

theorem import_resolves_exact_identity (c : Catalog) (requester : Path) (id : Symbol)
    (x : Item) (h : resolveImport c requester id = some x) :
    x.identity = id ∧ (requester = x.identity.modulePath ∨ x.public = true) := by
  unfold resolveImport at h
  cases found : lookup c id with
  | none => simp [found] at h
  | some y =>
    simp [found] at h
    have facts := lookup_sound c id y found
    have same : y = x := h.1
    have allowed : visible requester x = true := h.2
    subst x
    exact ⟨facts.2, by simpa [visible] using allowed⟩

theorem private_cross_module_rejected (c : Catalog) (requester : Path) (x : Item)
    (unique : UniqueCatalog c) (present : x ∈ c)
    (different : requester ≠ x.identity.modulePath) (privateItem : x.public = false) :
    resolveImport c requester x.identity = none := by
  simp [resolveImport, lookup_complete_unique c x.identity x unique present rfl,
    visible,different,privateItem]

theorem same_module_private_visible (c : Catalog) (x : Item)
    (unique : UniqueCatalog c) (present : x ∈ c) :
    resolveImport c x.identity.modulePath x.identity = some x := by
  simp [resolveImport, lookup_complete_unique c x.identity x unique present rfl,visible]

theorem public_cross_module_visible (c : Catalog) (requester : Path) (x : Item)
    (unique : UniqueCatalog c) (present : x ∈ c) (pub : x.public = true) :
    resolveImport c requester x.identity = some x := by
  simp [resolveImport, lookup_complete_unique c x.identity x unique present rfl,visible,pub]

theorem absent_import_fails (c : Catalog) (requester : Path) (id : Symbol)
    (absent : lookup c id = none) : resolveImport c requester id = none := by
  simp [resolveImport,absent]

-- Alias insertion is performed after a visibility-checked import and
-- collision validation. Resolving a qualified item to an alias changes
-- spelling, never the canonical identity.
def AliasMap := Name → Option Symbol

def bindAlias (aliases : AliasMap) (name : Name) (id : Symbol) : AliasMap :=
  fun query => if query = name then some id else aliases query

theorem alias_identity (aliases : AliasMap) (name : Name) (id : Symbol) :
    bindAlias aliases name id name = some id := by simp [bindAlias]

theorem alias_frame (aliases : AliasMap) (name other : Name) (id : Symbol)
    (different : other ≠ name) :
    bindAlias aliases name id other = aliases other := by simp [bindAlias,different]

def localIndex (name : Name) : List Name → Option Nat
  | [] => none
  | binder :: rest => if name = binder then some 0 else (localIndex name rest).map Nat.succ

inductive Atom where
  | bound : Nat → Atom
  | global : Symbol → Atom
  deriving DecidableEq, Repr

def resolveAtom (aliases : AliasMap) (binders : List Name) (name : Name) : Option Atom :=
  match localIndex name binders with
  | some i => some (.bound i)
  | none => (aliases name).map Atom.global

theorem nearest_binder_shadows_global (aliases : AliasMap) (name : Name)
    (rest : List Name) : resolveAtom aliases (name :: rest) name = some (.bound 0) := by
  simp [resolveAtom,localIndex]

theorem unrelated_binder_preserves_outer_index (aliases : AliasMap)
    (name binder : Name) (rest : List Name) (i : Nat)
    (different : name ≠ binder) (found : localIndex name rest = some i) :
    resolveAtom aliases (binder :: rest) name = some (.bound (i+1)) := by
  simp [resolveAtom,localIndex,different,found]

theorem alias_insertion_does_not_capture_local (aliases : AliasMap)
    (binders : List Name) (name alias : Name) (id : Symbol) (i : Nat)
    (localFound : localIndex name binders = some i) :
    resolveAtom (bindAlias aliases alias id) binders name =
      resolveAtom aliases binders name := by simp [resolveAtom,localFound]

theorem unbound_alias_resolves_exact_symbol (aliases : AliasMap)
    (binders : List Name) (name : Name) (id : Symbol)
    (unbound : localIndex name binders = none) :
    resolveAtom (bindAlias aliases name id) binders name = some (.global id) := by
  simp [resolveAtom,unbound,bindAlias]

-- Renaming only globally linked call identities cannot change the lexical
-- local indices or literal values. This small, executable expression model
-- uses one integer argument per call; arbitrary global functions are supplied
-- by the environment, not claimed to have been verified by this theorem.
inductive Expr (Id : Type) where
  | literal : Int → Expr Id
  | bound : Nat → Expr Id
  | call : Id → Expr Id → Expr Id
  | add : Expr Id → Expr Id → Expr Id
  | letValue : Expr Id → Expr Id → Expr Id

def rename {A B : Type} (f : A → B) : Expr A → Expr B
  | .literal v => .literal v
  | .bound i => .bound i
  | .call id arg => .call (f id) (rename f arg)
  | .add a b => .add (rename f a) (rename f b)
  | .letValue a b => .letValue (rename f a) (rename f b)

def eval {Id : Type} (calls : Id → Int → Int) (locals : List Int) : Expr Id → Option Int
  | .literal v => some v
  | .bound i => locals[i]?
  | .call id arg => (eval calls locals arg).map (calls id)
  | .add a b => do
    let x ← eval calls locals a
    let y ← eval calls locals b
    pure (x+y)
  | .letValue a b => do
    let v ← eval calls locals a
    eval calls (v :: locals) b

theorem rename_preserves_eval {A B : Type} (f : A → B)
    (calls : B → Int → Int) (locals : List Int) (e : Expr A) :
    eval calls locals (rename f e) = eval (fun id => calls (f id)) locals e := by
  induction e generalizing locals with
  | literal => rfl
  | bound => rfl
  | call id arg ih => simp [rename,eval,ih]
  | add a b iha ihb => simp [rename,eval,iha,ihb]
  | letValue a b iha ihb => simp [rename,eval,iha,ihb]

theorem mangling_preserves_eval (calls : Key → Int → Int) (locals : List Int)
    (e : Expr Symbol) :
    eval calls locals (rename key e) = eval (fun id => calls (key id)) locals e :=
  rename_preserves_eval key calls locals e

-- Small mathematical fixture: two identically spelled private functions
-- live in distinct modules; aliases select their different canonical IDs.
def alpha : Symbol := ⟨[[1]], [9]⟩
def beta : Symbol := ⟨[[2]], [9]⟩

def implementations (id : Key) (x : Int) : Int :=
  if id = key alpha then x + 1
  else if id = key beta then x + 2 else x

def fixture : Expr Symbol :=
  .letValue (.literal 10) (.add (.call alpha (.bound 0)) (.call beta (.bound 0)))

theorem distinct_module_composition (x : Int) :
    eval implementations [] (rename key (.letValue (.literal x)
      (.add (.call alpha (.bound 0)) (.call beta (.bound 0))))) = some (2*x+3) := by
  have separate : key beta ≠ key alpha := by decide
  simp [rename,eval,implementations,separate]
  omega

theorem collapse_same_spelling_breaks_semantics :
    ¬ ∃ (implementation : Name → Int → Int),
      implementation alpha.item 10 = 11 ∧ implementation beta.item 10 = 12 := by
  rintro ⟨implementation, ha, hb⟩
  have names : alpha.item = beta.item := rfl
  rw [names] at ha
  omega

theorem distinct_module_fixture : eval implementations [] (rename key fixture) = some 23 := by decide

theorem ambiguous_unframed_names_collision :
    ([[1],[2,3]] : Path).flatten = ([[1,2],[3]] : Path).flatten ∧
    encode [[1],[2,3]] ≠ encode [[1,2],[3]] := by decide

#print axioms framing_injective
#print axioms components_injective
#print axioms framed_symbol_injective
#print axioms key_injective
#print axioms same_item_different_modules
#print axioms root_child_disjoint
#print axioms lookup_sound
#print axioms lookup_complete_unique
#print axioms catalog_order_irrelevant
#print axioms import_resolves_exact_identity
#print axioms private_cross_module_rejected
#print axioms same_module_private_visible
#print axioms public_cross_module_visible
#print axioms absent_import_fails
#print axioms alias_identity
#print axioms alias_frame
#print axioms nearest_binder_shadows_global
#print axioms unrelated_binder_preserves_outer_index
#print axioms alias_insertion_does_not_capture_local
#print axioms unbound_alias_resolves_exact_symbol
#print axioms rename_preserves_eval
#print axioms mangling_preserves_eval
#print axioms distinct_module_composition
#print axioms collapse_same_spelling_breaks_semantics
#print axioms distinct_module_fixture
#print axioms ambiguous_unframed_names_collision

end SourceModuleModel
