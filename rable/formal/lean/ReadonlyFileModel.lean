import Lean

/-! Independent logical resource model for ordinary read-only file
outcomes. The host supplies outcomes, not a filesystem or a descriptor.
Logical identities occupy separate typed namespaces. Unknown offsets
are deliberate: a normal host read error need not preserve an offset.
-/
namespace ReadonlyFileModel

abbrev Byte := Fin 256

structure FileId where
  value : Nat
  deriving DecidableEq, Repr

structure BufferId where
  value : Nat
  deriving DecidableEq, Repr

inductive Kind where
  | bytes
  | text
  deriving DecidableEq, Repr

structure Buffer where
  kind : Kind
  capacity : Nat
  contents : List Byte
  deriving DecidableEq, Repr

structure File where
  offset : Option Nat
  deriving DecidableEq, Repr

inductive Reply where
  | empty
  | data (chunk : List Byte)
  | eof
  | error
  deriving DecidableEq, Repr

inductive Observation where
  | opened (path : BufferId) (file : FileId)
  | denied (path : BufferId) (attemptedHost : Bool)
  | read (file : FileId) (dest : BufferId) (requested : Nat) (reply : Reply)
  | closed (file : FileId) (success : Bool)
  deriving DecidableEq, Repr

structure State where
  next : Nat
  files : FileId → Option File
  buffers : BufferId → Option Buffer
  trace : List Observation
  requests : Nat

def Fresh (s : State) : Prop :=
  ∀ i : FileId, s.next ≤ i.value → s.files i = none

def set {K V : Type} [DecidableEq K] (m : K → Option V)
    (key : K) (value : Option V) : K → Option V :=
  fun i => if i = key then value else m i

@[simp] theorem set_same {K V : Type} [DecidableEq K]
    (m : K → Option V) (key : K) (v : Option V) :
    set m key v key = v := by simp [set]

@[simp] theorem set_other {K V : Type} [DecidableEq K]
    (m : K → Option V) (key i : K) (v : Option V) (h : i ≠ key) :
    set m key v i = m i := by simp [set,h]

def initial (buffers : BufferId → Option Buffer) : State :=
  {next := 0, files := fun _ => none, buffers, trace := [], requests := 0}

theorem init_fresh (buffers : BufferId → Option Buffer) :
    Fresh (initial buffers) := by
  intro i _
  rfl

def storageValid (b : Buffer) : Prop := b.contents.length ≤ b.capacity

def pathValid (b : Buffer) : Bool :=
  b.contents.length > 0 && b.contents.length ≤ 4095 &&
    b.contents.all (fun byte => byte != 0)

def openNew (s : State) (path : BufferId) : State :=
  let id : FileId := ⟨s.next⟩
  {s with next := s.next + 1, files := set s.files id (some ⟨some 0⟩), trace := s.trace ++ [.opened path id]}

def denied (s : State) (path : BufferId) (attemptedHost : Bool) : State :=
  {s with trace := s.trace ++ [.denied path attemptedHost]}

-- Admission of a live, well-formed path and appropriate access is
-- assumed at this boundary. Host success is possible only for a valid
-- pathname, and denial can occur even for such a path.
def openReadOnly (s : State) (path : BufferId) (hostSuccess : Bool) :
    Option (Option FileId × State) :=
  match s.buffers path with
  | none => none
  | some b =>
      if b.contents.length ≤ b.capacity then
        if pathValid b then
          if hostSuccess then some (some ⟨s.next⟩, openNew s path)
          else some (none, denied s path true)
        else some (none, denied s path false)
      else none

theorem open_fresh_identity (s : State) (path : BufferId) (fresh : Fresh s) :
    s.files ⟨s.next⟩ = none ∧ (openNew s path).files ⟨s.next⟩ = some ⟨some 0⟩ :=
  ⟨fresh _ (by simp), by simp [openNew]⟩

theorem open_preserves_fresh (s : State) (path : BufferId) (fresh : Fresh s) :
    Fresh (openNew s path) := by
  intro i h
  simp [openNew] at h ⊢
  have neq : i ≠ ⟨s.next⟩ := by
    intro eq
    rw [eq] at h
    change s.next + 1 ≤ s.next at h
    omega
  rw [set_other _ _ _ _ neq]
  apply fresh
  omega

theorem open_peer (s : State) (path : BufferId) (peer : FileId)
    (different : peer.value ≠ s.next) :
    (openNew s path).files peer = s.files peer := by
  apply set_other
  intro h
  exact different (congrArg FileId.value h)

theorem open_buffer_frame (s : State) (path : BufferId) :
    (openNew s path).buffers = s.buffers ∧ (openNew s path).requests = s.requests :=
  ⟨rfl,rfl⟩

theorem open_denial_frame (s : State) (path : BufferId) (attemptedHost : Bool) :
    (denied s path attemptedHost).files = s.files ∧
    (denied s path attemptedHost).buffers = s.buffers ∧
    (denied s path attemptedHost).next = s.next ∧
    (denied s path attemptedHost).requests = s.requests := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem open_denied (s out : State) (path : BufferId) (hostSuccess : Bool)
    (h : openReadOnly s path hostSuccess = some (none,out)) :
    out.files = s.files ∧ out.buffers = s.buffers ∧
    out.next = s.next ∧ out.requests = s.requests := by
  unfold openReadOnly at h
  split at h
  · simp at h
  · split at h
    · split at h
      · split at h
        · simp at h
        · cases h
          exact open_denial_frame _ _ _
      · cases h
        exact open_denial_frame _ _ _
    · simp at h

theorem open_success_exact (s out : State) (path : BufferId) (hostSuccess : Bool)
    (id : FileId) (h : openReadOnly s path hostSuccess = some (some id,out)) :
    id = ⟨s.next⟩ ∧ out = openNew s path := by
  unfold openReadOnly at h
  split at h
  · simp at h
  · split at h
    · split at h
      · split at h
        · cases h
          exact ⟨rfl,rfl⟩
        · simp at h
      · simp at h
    · simp at h

def validReply (requested : Nat) : Reply → Prop
  | .empty => requested = 0
  | .data q => 0 < q.length ∧ q.length ≤ requested
  | .eof | .error => 0 < requested

instance (r : Reply) (requested : Nat) : Decidable (validReply requested r) := by
  cases r <;> unfold validReply <;> infer_instance

def appended (b : Buffer) (reply : Reply) : Buffer :=
  match reply with
  | .data q => {b with contents := b.contents ++ q}
  | _ => b

def advanced (f : File) (reply : Reply) : File :=
  match reply with
  | .data q => {offset := f.offset.map (fun n => n + q.length)}
  | .error => {offset := none}
  | _ => f

def readUpdated (s : State) (id : FileId) (dest : BufferId)
    (f : File) (b : Buffer) (requested : Nat) (reply : Reply) : State :=
  {s with files := set s.files id (some (advanced f reply)), buffers := set s.buffers dest (some (appended b reply)), requests := s.requests + (if requested = 0 then 0 else 1), trace := s.trace ++ [.read id dest requested reply]}

def readInto (s : State) (id : FileId) (dest : BufferId)
    (requested : Nat) (reply : Reply) : Option State :=
  match s.files id, s.buffers dest with
  | some f, some b =>
      if b.kind = .bytes ∧ b.contents.length ≤ b.capacity ∧
          requested ≤ b.capacity - b.contents.length ∧ validReply requested reply then
        some (readUpdated s id dest f b requested reply)
      else none
  | _, _ => none

theorem read_extract (s out : State) (id : FileId) (dest : BufferId)
    (requested : Nat) (reply : Reply) (h : readInto s id dest requested reply = some out) :
    ∃ f b, s.files id = some f ∧ s.buffers dest = some b ∧
      b.kind = .bytes ∧ storageValid b ∧ requested ≤ b.capacity - b.contents.length ∧
      validReply requested reply ∧ out = readUpdated s id dest f b requested reply := by
  unfold readInto at h
  split at h
  · rename_i f b hf hb
    split at h
    · rename_i guard
      exact ⟨f,b,hf,hb,guard.1,guard.2.1,guard.2.2.1,guard.2.2.2,(Option.some.inj h).symm⟩
    · simp at h
  · simp at h

theorem read_data_exact (s out : State) (id : FileId) (dest : BufferId)
    (requested : Nat) (q : List Byte) (h : readInto s id dest requested (.data q) = some out) :
    ∃ b, s.buffers dest = some b ∧
      out.buffers dest = some {b with contents := b.contents ++ q} ∧
      0 < q.length ∧ q.length ≤ requested ∧
      (b.contents ++ q).length ≤ b.capacity := by
  obtain ⟨f,b,_,hb,_,bound,spare,reply,eq⟩ := read_extract _ _ _ _ _ _ h
  subst out
  exact ⟨b,hb,by simp [readUpdated,appended],reply.1,reply.2,by
    simp
    unfold storageValid at bound
    have qle := reply.2
    omega⟩

theorem read_file_peer (s out : State) (id peer : FileId) (dest : BufferId)
    (different : peer ≠ id) (requested : Nat) (reply : Reply)
    (h : readInto s id dest requested reply = some out) :
    out.files peer = s.files peer := by
  obtain ⟨f,b,_,_,_,_,_,_,eq⟩ := read_extract _ _ _ _ _ _ h
  simp [eq,readUpdated,different]

theorem read_buffer_peer (s out : State) (id : FileId) (dest peer : BufferId)
    (different : peer ≠ dest) (requested : Nat) (reply : Reply)
    (h : readInto s id dest requested reply = some out) :
    out.buffers peer = s.buffers peer := by
  obtain ⟨f,b,_,_,_,_,_,_,eq⟩ := read_extract _ _ _ _ _ _ h
  simp [eq,readUpdated,different]

theorem read_live (s out : State) (id : FileId) (dest : BufferId)
    (requested : Nat) (reply : Reply) (h : readInto s id dest requested reply = some out) :
    ∃ f, out.files id = some f := by
  obtain ⟨f,b,_,_,_,_,_,_,eq⟩ := read_extract _ _ _ _ _ _ h
  exact ⟨advanced f reply,by simp [eq,readUpdated]⟩

theorem read_data_offset (s out : State) (id : FileId) (dest : BufferId)
    (requested : Nat) (q : List Byte) (offset : Nat)
    (before : s.files id = some ⟨some offset⟩)
    (h : readInto s id dest requested (.data q) = some out) :
    out.files id = some ⟨some (offset + q.length)⟩ := by
  obtain ⟨f,b,hf,_,_,_,_,_,eq⟩ := read_extract _ _ _ _ _ _ h
  rw [before] at hf
  cases hf
  simp [eq,readUpdated,advanced]

theorem read_error_offset_unknown (s out : State) (id : FileId) (dest : BufferId)
    (requested : Nat) (h : readInto s id dest requested .error = some out) :
    out.files id = some ⟨none⟩ := by
  obtain ⟨f,b,_,_,_,_,_,_,eq⟩ := read_extract _ _ _ _ _ _ h
  simp [eq,readUpdated,advanced]

theorem read_nodata_frame (s out : State) (id : FileId) (dest : BufferId)
    (requested : Nat) (reply : Reply)
    (nodata : reply = .empty ∨ reply = .eof ∨ reply = .error)
    (h : readInto s id dest requested reply = some out) :
    out.buffers = s.buffers := by
  obtain ⟨f,b,_,hb,_,_,_,_,eq⟩ := read_extract _ _ _ _ _ _ h
  subst out
  funext peer
  by_cases same : peer = dest
  · subst peer
    rcases nodata with rfl | rfl | rfl <;> simp [readUpdated,appended,hb]
  · simp [readUpdated,same]

theorem read_requests (s out : State) (id : FileId) (dest : BufferId)
    (requested : Nat) (reply : Reply) (h : readInto s id dest requested reply = some out) :
    out.requests = s.requests + (if requested = 0 then 0 else 1) ∧
    out.trace = s.trace ++ [.read id dest requested reply] ∧ out.next = s.next := by
  obtain ⟨f,b,_,_,_,_,_,_,eq⟩ := read_extract _ _ _ _ _ _ h
  exact ⟨by simp [eq,readUpdated],by simp [eq,readUpdated],by simp [eq,readUpdated]⟩

theorem read_empty_not_eof (s out : State) (id : FileId) (dest : BufferId)
    (reply : Reply) (h : readInto s id dest 0 reply = some out) :
    reply = .empty ∧ out.requests = s.requests := by
  obtain ⟨f,b,_,_,_,_,_,valid,eq⟩ := read_extract _ _ _ _ _ _ h
  cases reply with
  | empty => exact ⟨rfl,by simp [eq,readUpdated]⟩
  | data q => change 0 < q.length ∧ q.length ≤ 0 at valid; omega
  | eof => simp [validReply] at valid
  | error => simp [validReply] at valid

theorem read_reject_text (s : State) (id : FileId) (dest : BufferId)
    (b : Buffer) (hb : s.buffers dest = some b) (text : b.kind = .text)
    (requested : Nat) (reply : Reply) : readInto s id dest requested reply = none := by
  unfold readInto
  rw [hb]
  cases h : s.files id <;> simp [text]

theorem read_preserves_fresh (s out : State) (id : FileId) (dest : BufferId)
    (requested : Nat) (reply : Reply) (fresh : Fresh s)
    (h : readInto s id dest requested reply = some out) : Fresh out := by
  obtain ⟨f,b,hf,_,_,_,_,_,eq⟩ := read_extract _ _ _ _ _ _ h
  intro i bound
  subst out
  change s.next ≤ i.value at bound
  have ni := fresh i bound
  have diff : i ≠ id := by
    intro same
    rw [same,hf] at ni
    contradiction
  simp [readUpdated,diff,ni]

def closed (s : State) (id : FileId) (success : Bool) : State :=
  {s with files := set s.files id none, trace := s.trace ++ [.closed id success]}

def close (s : State) (id : FileId) (success : Bool) : Option State :=
  match s.files id with
  | none => none
  | some _ => some (closed s id success)

theorem close_consumes (s out : State) (id : FileId) (success : Bool)
    (h : close s id success = some out) :
    out.files id = none ∧ out.buffers = s.buffers ∧
    out.next = s.next ∧ out.requests = s.requests ∧
    out.trace = s.trace ++ [.closed id success] := by
  unfold close at h
  split at h
  · simp at h
  · cases h
    simp [closed]

theorem close_file_peer (s out : State) (id peer : FileId)
    (different : peer ≠ id) (success : Bool) (h : close s id success = some out) :
    out.files peer = s.files peer := by
  unfold close at h
  split at h
  · simp at h
  · cases h
    simp [closed,different]

theorem close_preserves_fresh (s out : State) (id : FileId) (success : Bool)
    (fresh : Fresh s) (h : close s id success = some out) : Fresh out := by
  unfold close at h
  split at h
  · simp at h
  · cases h
    intro i hi
    change s.next ≤ i.value at hi
    simp [closed,set,fresh i hi]

theorem close_no_retry (s out : State) (id : FileId) (success retry : Bool)
    (h : close s id success = some out) : close out id retry = none := by
  simp [close,(close_consumes _ _ _ _ h).1]

theorem closed_no_read (s out : State) (id : FileId) (success : Bool)
    (dest : BufferId) (requested : Nat) (reply : Reply)
    (h : close s id success = some out) : readInto out id dest requested reply = none := by
  simp [readInto,(close_consumes _ _ _ _ h).1]

theorem reopened_distinct (s out : State) (id : FileId) (success : Bool)
    (path : BufferId) (live : ∃ f, s.files id = some f) (fresh : Fresh s)
    (h : close s id success = some out) :
    (⟨out.next⟩ : FileId) ≠ id ∧ (openNew out path).files id = none := by
  obtain ⟨f,hf⟩ := live
  have lt : id.value < s.next := by
    by_cases hge : s.next ≤ id.value
    · have absent := fresh id hge
      rw [hf] at absent
      contradiction
    · omega
  have frames := close_consumes _ _ _ _ h
  have different : id.value ≠ out.next := by rw [frames.2.2.1]; omega
  exact ⟨by intro eq; exact different (congrArg FileId.value eq.symm),by
    rw [open_peer _ _ _ different,frames.1]⟩

theorem open_invalid_path (s : State) (path : BufferId) (hostSuccess : Bool)
    (b : Buffer) (hb : s.buffers path = some b)
    (fit : b.contents.length ≤ b.capacity) (bad : pathValid b = false) :
    openReadOnly s path hostSuccess = some (none,denied s path false) := by
  simp [openReadOnly,hb,fit,bad]

theorem open_host_denial (s : State) (path : BufferId)
    (b : Buffer) (hb : s.buffers path = some b)
    (fit : b.contents.length ≤ b.capacity) (good : pathValid b = true) :
    openReadOnly s path false = some (none,denied s path true) := by
  simp [openReadOnly,hb,fit,good]

theorem read_empty_or_eof_offset (s out : State) (id : FileId) (dest : BufferId)
    (requested : Nat) (reply : Reply) (nodata : reply = .empty ∨ reply = .eof)
    (h : readInto s id dest requested reply = some out) :
    out.files id = s.files id := by
  obtain ⟨f,b,hf,_,_,_,_,_,eq⟩ := read_extract _ _ _ _ _ _ h
  rcases nodata with rfl | rfl <;> simp [eq,readUpdated,advanced,hf]

theorem read_unknown_stays_unknown (s out : State) (id : FileId) (dest : BufferId)
    (requested : Nat) (q : List Byte)
    (before : s.files id = some ⟨none⟩)
    (h : readInto s id dest requested (.data q) = some out) :
    out.files id = some ⟨none⟩ := by
  obtain ⟨f,b,hf,_,_,_,_,_,eq⟩ := read_extract _ _ _ _ _ _ h
  rw [before] at hf
  cases hf
  simp [eq,readUpdated,advanced]

theorem read_reject_over_request (s out : State) (id : FileId) (dest : BufferId)
    (requested : Nat) (reply : Reply) (b : Buffer)
    (hb : s.buffers dest = some b) (bad : b.capacity - b.contents.length < requested) :
    readInto s id dest requested reply ≠ some out := by
  intro h
  obtain ⟨_,actual,_,ha,_,_,bound,_,_⟩ := read_extract _ _ _ _ _ _ h
  rw [hb] at ha
  cases ha
  omega

theorem read_reject_empty_data (s out : State) (id : FileId) (dest : BufferId)
    (requested : Nat) : readInto s id dest requested (.data []) ≠ some out := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,valid,_⟩ := read_extract _ _ _ _ _ _ h
  simp [validReply] at valid

-- Resource steps are logical transitions only. No process fault,
-- nonreturning host operation or external effect is simulated here.
inductive Step : State → State → Prop where
  | openFile {s out path success id}
      (h : openReadOnly s path success = some (id,out)) : Step s out
  | readFile {s out id dest requested reply}
      (h : readInto s id dest requested reply = some out) : Step s out
  | closeFile {s out id success}
      (h : close s id success = some out) : Step s out

theorem step_fresh {s out : State} (h : Step s out) (fresh : Fresh s) : Fresh out := by
  cases h with
  | openFile h =>
      rename_i path success id
      cases id with
      | none =>
          have frame := open_denied _ _ _ _ h
          intro i hi
          rw [frame.2.2.1] at hi
          rw [frame.1]
          exact fresh i hi
      | some fid =>
          rw [(open_success_exact _ _ _ _ _ h).2]
          exact open_preserves_fresh _ _ fresh
  | readFile h => exact read_preserves_fresh _ _ _ _ _ _ fresh h
  | closeFile h => exact close_preserves_fresh _ _ _ _ fresh h

def Retired (s : State) (id : FileId) : Prop :=
  id.value < s.next ∧ s.files id = none

theorem step_retired {s out : State} (h : Step s out) (id : FileId)
    (retired : Retired s id) : Retired out id := by
  obtain ⟨lt,absent⟩ := retired
  cases h with
  | openFile h =>
      rename_i path success result
      cases result with
      | none =>
          have frame := open_denied _ _ _ _ h
          exact ⟨by rw [frame.2.2.1]; exact lt, by rw [frame.1]; exact absent⟩
      | some fid =>
          rw [(open_success_exact _ _ _ _ _ h).2]
          exact ⟨by change id.value < s.next + 1; omega, by rw [open_peer _ _ _ (by omega), absent]⟩
  | readFile h =>
      rename_i file dest requested reply
      have frame := read_requests _ _ _ _ _ _ h
      have different : id ≠ file := by
        intro eq
        obtain ⟨_,_,live,_,_,_,_,_,_⟩ := read_extract _ _ _ _ _ _ h
        rw [← eq,absent] at live
        contradiction
      exact ⟨by rw [frame.2.2]; exact lt, by rw [read_file_peer _ _ _ _ _ different _ _ h, absent]⟩
  | closeFile h =>
      rename_i file success
      have frame := close_consumes _ _ _ _ h
      refine ⟨by rw [frame.2.2.1]; exact lt, ?_⟩
      by_cases eq : id = file
      · rw [eq,frame.1]
      · rw [close_file_peer _ _ _ _ eq _ h,absent]

theorem close_retires {s out : State} (id : FileId) (success : Bool)
    (fresh : Fresh s) (h : close s id success = some out) : Retired out id := by
  have frame := close_consumes _ _ _ _ h
  refine ⟨?_, frame.1⟩
  rw [frame.2.2.1]
  by_cases ge : s.next ≤ id.value
  · have absent := fresh id ge
    simp [close,absent] at h
  · omega

inductive Run : State → State → Prop where
  | nil (s : State) : Run s s
  | cons {s mid out} : Step s mid → Run mid out → Run s out

theorem run_fresh {s out : State} (run : Run s out) (fresh : Fresh s) : Fresh out := by
  induction run with
  | nil => exact fresh
  | cons step _ ih => exact ih (step_fresh step fresh)

theorem run_no_resurrection {s out : State} (run : Run s out)
    (id : FileId) (retired : Retired s id) : Retired out id := by
  induction run with
  | nil => exact retired
  | cons step _ ih => exact ih (step_retired step id retired)

theorem closed_forever {s mid out : State} (id : FileId) (success : Bool)
    (fresh : Fresh s) (closeOk : close s id success = some mid) (run : Run mid out) :
    out.files id = none := (run_no_resurrection run id (close_retires id success fresh closeOk)).2

theorem open_admitted_success (s : State) (path : BufferId)
    (b : Buffer) (hb : s.buffers path = some b)
    (fit : storageValid b) (good : pathValid b = true) :
    openReadOnly s path true = some (some ⟨s.next⟩,openNew s path) := by
  simp [openReadOnly,hb,storageValid] at fit ⊢
  simp [fit,good]

theorem read_admitted (s : State) (id : FileId) (dest : BufferId)
    (f : File) (b : Buffer) (hf : s.files id = some f) (hb : s.buffers dest = some b)
    (kind : b.kind = .bytes) (fit : storageValid b)
    (requested : Nat) (spare : requested ≤ b.capacity - b.contents.length)
    (reply : Reply) (valid : validReply requested reply) :
    readInto s id dest requested reply = some (readUpdated s id dest f b requested reply) := by
  unfold storageValid at fit
  simp [readInto,hf,hb,kind,fit,spare,valid]

theorem close_admitted (s : State) (id : FileId) (f : File)
    (live : s.files id = some f) (success : Bool) :
    close s id success = some (closed s id success) := by
  simp [close,live]

theorem close_same_resources (s : State) (id : FileId) :
    (closed s id true).files = (closed s id false).files ∧
    (closed s id true).buffers = (closed s id false).buffers ∧
    (closed s id true).next = (closed s id false).next := by
  exact ⟨rfl,rfl,rfl⟩

#print axioms set_same
#print axioms set_other
#print axioms init_fresh
#print axioms open_fresh_identity
#print axioms open_preserves_fresh
#print axioms open_peer
#print axioms open_buffer_frame
#print axioms open_denial_frame
#print axioms open_denied
#print axioms open_success_exact
#print axioms read_extract
#print axioms read_data_exact
#print axioms read_file_peer
#print axioms read_buffer_peer
#print axioms read_live
#print axioms read_data_offset
#print axioms read_error_offset_unknown
#print axioms read_nodata_frame
#print axioms read_requests
#print axioms read_empty_not_eof
#print axioms read_reject_text
#print axioms read_preserves_fresh
#print axioms close_consumes
#print axioms close_file_peer
#print axioms close_preserves_fresh
#print axioms close_no_retry
#print axioms closed_no_read
#print axioms reopened_distinct

#print axioms open_invalid_path
#print axioms open_host_denial
#print axioms read_empty_or_eof_offset
#print axioms read_unknown_stays_unknown
#print axioms read_reject_over_request
#print axioms read_reject_empty_data
#print axioms step_fresh
#print axioms step_retired
#print axioms close_retires
#print axioms run_fresh
#print axioms run_no_resurrection
#print axioms closed_forever

#print axioms open_admitted_success
#print axioms read_admitted
#print axioms close_admitted
#print axioms close_same_resources

end ReadonlyFileModel
