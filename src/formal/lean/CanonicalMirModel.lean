import Lean

/-! Independent canonical framing model using true finite bytes and fixed
    little-endian lengths. Abstract tags stand for ordered artifact fields,
    not the complete MIR syntax or the implementation's numeric tag table. -/
namespace CanonicalMirModel

abbrev Byte := Fin 256

def le : Nat → Nat → List Byte
  | 0, _ => []
  | n+1, x => ⟨x%256,Nat.mod_lt _ (by decide)⟩ :: le n (x/256)

def fromLE : List Byte → Nat
  | [] => 0
  | b::bs => b.val + 256*fromLE bs

theorem le_length (n x : Nat) : (le n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [le,ih]

theorem from_le_exact (n x : Nat) (bounded : x<256^n) : fromLE (le n x)=x := by
  induction n generalizing x with
  | zero => simp [le,fromLE] at *; omega
  | succ n ih =>
      have divBound : x/256 < 256^n :=
        (Nat.div_lt_iff_lt_mul (by decide : 0<256)).mpr (by simpa [Nat.pow_succ] using bounded)
      simp [le,fromLE,ih _ divBound,Nat.mod_add_div]

theorem from_le_bound (bytes : List Byte) : fromLE bytes < 256^bytes.length := by
  induction bytes with
  | nil => decide
  | cons b bs ih =>
      have bound := b.isLt
      simp [fromLE,Nat.pow_succ]
      omega

theorem le_from_exact (bytes : List Byte) : le bytes.length (fromLE bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
      have bound := b.isLt
      have low : (b.val+256*fromLE bs)%256 = b.val := by omega
      have high : (b.val+256*fromLE bs)/256 = fromLE bs := by omega
      simp [le,fromLE,low,high,ih]

theorem le_injective (n a b : Nat) (ha : a<256^n) (hb : b<256^n)
    (same : le n a = le n b) : a=b := by
  have eq := congrArg fromLE same
  rw [from_le_exact n a ha,from_le_exact n b hb] at eq
  exact eq

theorem word64_exact (x : Nat) (h : x<18446744073709551616) :
    fromLE (le 8 x)=x := from_le_exact 8 x h

theorem little_endian_fixture : le 4 16909060 = [4,3,2,1] := by decide

inductive Tag where
  | declaration | expression | check
  deriving DecidableEq

def tagByte : Tag → Byte
  | .declaration => 1
  | .expression => 2
  | .check => 3

def parseTag (b : Byte) : Option Tag :=
  if b=1 then some .declaration else if b=2 then some .expression
  else if b=3 then some .check else none

theorem tag_roundtrip (t : Tag) : parseTag (tagByte t) = some t := by cases t <;> decide

theorem tag_exact (b : Byte) (t : Tag) :
    parseTag b = some t ↔ b=tagByte t := by
  constructor
  · intro h
    unfold parseTag at h
    split at h
    · have eq := Option.some.inj h
      subst t
      assumption
    · split at h
      · have eq := Option.some.inj h
        subst t
        assumption
      · split at h
        · have eq := Option.some.inj h
          subst t
          assumption
        · contradiction
  · intro h
    rw [h,tag_roundtrip]

theorem unknown_tag_rejected (b : Byte) (h : b≠1 ∧ b≠2 ∧ b≠3) :
    parseTag b = none := by simp [parseTag,h.1,h.2.1,h.2.2]

structure Frame where
  tag : Tag
  payload : List Byte
  deriving DecidableEq

def encodePayload (payload : List Byte) : List Byte :=
  le 8 payload.length ++ payload

def encodeFrame (f : Frame) : List Byte :=
  tagByte f.tag :: encodePayload f.payload

-- Inspect the fixed length header and enforce the cap/available extent
-- before exposing a payload. The remainder is explicit, never discarded.
def decodePayload (limit : Nat) (input : List Byte) :
    Option (List Byte × List Byte) :=
  if 8 ≤ input.length then
    let size := fromLE (input.take 8)
    let rest := input.drop 8
    if size ≤ limit ∧ size ≤ rest.length then
      some (rest.take size, rest.drop size)
    else none
  else none

def decodePrefix (limit : Nat) : List Byte → Option (Frame × List Byte)
  | [] => none
  | t::rest => do
      let tag ← parseTag t
      let (payload,tail) ← decodePayload limit rest
      pure (⟨tag,payload⟩,tail)

def decodeFrame (limit : Nat) (bytes : List Byte) : Option Frame :=
  match decodePrefix limit bytes with
  | some (f,[]) => some f
  | _ => none

theorem payload_roundtrip (limit : Nat) (payload tail : List Byte)
    (cap : payload.length ≤ limit) (word : payload.length < 256^8) :
    decodePayload limit (encodePayload payload ++ tail) = some (payload,tail) := by
  have headerTake : (encodePayload payload ++ tail).take 8 = le 8 payload.length := by
    simpa only [encodePayload,List.append_assoc,le_length] using
      (List.take_left (l₁:=le 8 payload.length) (l₂:=payload++tail))
  have headerDrop : (encodePayload payload ++ tail).drop 8 = payload++tail := by
    simpa only [encodePayload,List.append_assoc,le_length] using
      (List.drop_left (l₁:=le 8 payload.length) (l₂:=payload++tail))
  have headerAvailable : 8 ≤ (encodePayload payload ++ tail).length := by
    simp [encodePayload,le_length]
  unfold decodePayload
  rw [if_pos headerAvailable]
  simp only [headerTake,headerDrop,from_le_exact _ _ word]
  have bounded : payload.length ≤ limit ∧ payload.length ≤ (payload++tail).length := by
    exact ⟨cap,by simp⟩
  rw [if_pos bounded]
  simp

theorem payload_exact (limit : Nat) (input payload tail : List Byte)
    (accepted : decodePayload limit input = some (payload,tail)) :
    input = encodePayload payload ++ tail ∧ payload.length ≤ limit := by
  by_cases header : 8 ≤ input.length
  · rw [decodePayload,if_pos header] at accepted
    let size := fromLE (input.take 8)
    let rest := input.drop 8
    change (if size ≤ limit ∧ size ≤ rest.length then
      some (rest.take size,rest.drop size) else none) = some (payload,tail) at accepted
    split at accepted
    · rename_i bounded
      have pairEq := Option.some.inj accepted
      have hp := congrArg Prod.fst pairEq
      have ht := congrArg Prod.snd pairEq
      change rest.take size = payload at hp
      change rest.drop size = tail at ht
      have payloadLen : payload.length = size := by
        rw [← hp,List.length_take,Nat.min_eq_left bounded.2]
      have headerLen : (input.take 8).length=8 := by
        simp [List.length_take,Nat.min_eq_left header]
      have headerExact : le 8 size = input.take 8 := by
        simpa only [headerLen,size] using (le_from_exact (input.take 8))
      have restExact : rest=payload++tail := by
        rw [← hp,← ht,List.take_append_drop]
      constructor
      · calc
          input = input.take 8 ++ rest := (List.take_append_drop 8 input).symm
          _ = encodePayload payload ++ tail := by
            rw [← headerExact,restExact,encodePayload,payloadLen,List.append_assoc]
      · rw [payloadLen]
        exact bounded.1
    · contradiction
  · rw [decodePayload,if_neg header] at accepted
    contradiction

theorem prefix_roundtrip (limit : Nat) (f : Frame) (tail : List Byte)
    (cap : f.payload.length ≤ limit) (word : f.payload.length < 256^8) :
    decodePrefix limit (encodeFrame f ++ tail) = some (f,tail) := by
  cases f
  simp [encodeFrame,decodePrefix,tag_roundtrip,payload_roundtrip _ _ _ cap word]

theorem prefix_exact (limit : Nat) (input : List Byte) (f : Frame) (tail : List Byte)
    (accepted : decodePrefix limit input = some (f,tail)) :
    input = encodeFrame f ++ tail ∧ f.payload.length ≤ limit := by
  cases input with
  | nil => simp [decodePrefix] at accepted
  | cons b rest =>
      cases tagProof : parseTag b with
      | none => simp [decodePrefix,tagProof] at accepted
      | some tag =>
          cases payloadProof : decodePayload limit rest with
          | none => simp [decodePrefix,tagProof,payloadProof] at accepted
          | some pair =>
              obtain ⟨payload,remainder⟩ := pair
              simp [decodePrefix,tagProof,payloadProof] at accepted
              obtain ⟨frameEq,tailEq⟩ := accepted
              subst f
              subst tail
              have exactPayload := payload_exact limit rest payload remainder payloadProof
              have exactTag := (tag_exact b tag).mp tagProof
              exact ⟨by simp [encodeFrame,exactTag,exactPayload.1],exactPayload.2⟩

theorem frame_roundtrip (limit : Nat) (f : Frame)
    (cap : f.payload.length ≤ limit) (word : f.payload.length < 256^8) :
    decodeFrame limit (encodeFrame f) = some f := by
  have h := prefix_roundtrip limit f [] cap word
  simp [decodeFrame] at h ⊢
  rw [h]

theorem frame_exact (limit : Nat) (input : List Byte) (f : Frame)
    (accepted : decodeFrame limit input = some f) :
    input = encodeFrame f ∧ f.payload.length ≤ limit := by
  cases h : decodePrefix limit input with
  | none => simp [decodeFrame,h] at accepted
  | some pair =>
      obtain ⟨frame,tail⟩ := pair
      cases tail with
      | nil =>
          simp [decodeFrame,h] at accepted
          subst f
          simpa using prefix_exact limit input frame [] h
      | cons b bs => simp [decodeFrame,h] at accepted

theorem trailing_rejected (limit : Nat) (f : Frame) (tail : List Byte)
    (cap : f.payload.length ≤ limit) (word : f.payload.length < 256^8)
    (extra : tail ≠ []) : decodeFrame limit (encodeFrame f ++ tail) = none := by
  rw [decodeFrame,prefix_roundtrip _ _ _ cap word]
  cases tail with
  | nil => contradiction
  | cons b bs => rfl

theorem short_header_rejected (limit : Nat) (input : List Byte) (short : input.length<8) :
    decodePayload limit input = none := by simp [decodePayload,Nat.not_le_of_lt short]

theorem truncated_payload_rejected (limit : Nat) (input : List Byte)
    (header : 8 ≤ input.length) (short : (input.drop 8).length < fromLE (input.take 8)) :
    decodePayload limit input = none := by
  unfold decodePayload
  rw [if_pos header]
  exact if_neg (fun h => Nat.not_le_of_lt short h.2)

theorem oversized_payload_rejected (limit : Nat) (input : List Byte)
    (header : 8 ≤ input.length) (oversized : limit < fromLE (input.take 8)) :
    decodePayload limit input = none := by simp [decodePayload,header,Nat.not_le_of_lt oversized]

theorem frame_injective (limit : Nat) (a b : Frame)
    (ha : a.payload.length ≤ limit ∧ a.payload.length < 256^8)
    (hb : b.payload.length ≤ limit ∧ b.payload.length < 256^8)
    (same : encodeFrame a = encodeFrame b) : a=b := by
  have eq := congrArg (decodeFrame limit) same
  rw [frame_roundtrip _ _ ha.1 ha.2,frame_roundtrip _ _ hb.1 hb.2] at eq
  exact Option.some.inj eq

theorem changed_frame_distinct (limit : Nat) (a b : Frame)
    (ha : a.payload.length ≤ limit ∧ a.payload.length < 256^8)
    (hb : b.payload.length ≤ limit ∧ b.payload.length < 256^8)
    (different : a≠b) : encodeFrame a ≠ encodeFrame b :=
  fun same => different (frame_injective limit a b ha hb same)

-- Ordered vectors have their own length, not an unordered digest.
def flattenFrames : List Frame → List Byte
  | [] => []
  | f::fs => encodeFrame f ++ flattenFrames fs

def decodeN (limit : Nat) : Nat → List Byte → Option (List Frame × List Byte)
  | 0, input => some ([],input)
  | n+1, input => do
      let (f,rest) ← decodePrefix limit input
      let (fs,tail) ← decodeN limit n rest
      pure (f::fs,tail)

def BoundedFrames (limit : Nat) (frames : List Frame) : Prop :=
  ∀ f ∈ frames, f.payload.length ≤ limit ∧ f.payload.length < 256^8

theorem flat_frames_size_bound (limit : Nat) (frames : List Frame)
    (h : BoundedFrames limit frames) :
    (flattenFrames frames).length ≤ frames.length*(limit+9) := by
  induction frames with
  | nil => simp [flattenFrames]
  | cons f fs ih =>
      have hf := (h f (by simp)).1
      have rest : BoundedFrames limit fs := fun x hx => h x (by simp [hx])
      have bound := ih rest
      simp [flattenFrames,encodeFrame,encodePayload,le_length,Nat.succ_mul]
      omega

theorem ordered_frames_roundtrip (limit : Nat) (frames : List Frame) (tail : List Byte)
    (h : BoundedFrames limit frames) :
    decodeN limit frames.length (flattenFrames frames ++ tail) = some (frames,tail) := by
  induction frames with
  | nil => rfl
  | cons f fs ih =>
      have hf := h f (by simp)
      have rest : BoundedFrames limit fs := fun x hx => h x (by simp [hx])
      simp [decodeN,flattenFrames,List.append_assoc,prefix_roundtrip _ _ _ hf.1 hf.2,ih rest]

theorem decodeN_exact (limit n : Nat) (input : List Byte) (frames : List Frame)
    (tail : List Byte) (accepted : decodeN limit n input = some (frames,tail)) :
    input = flattenFrames frames ++ tail ∧ frames.length=n := by
  induction n generalizing input frames tail with
  | zero =>
      simp [decodeN] at accepted
      obtain ⟨eqFrames,eqTail⟩ := accepted
      subst frames
      subst tail
      simp [flattenFrames]
  | succ n ih =>
      cases headProof : decodePrefix limit input with
      | none => simp [decodeN,headProof] at accepted
      | some head =>
          obtain ⟨f,remaining⟩ := head
          cases tailProof : decodeN limit n remaining with
          | none => simp [decodeN,headProof,tailProof] at accepted
          | some rest =>
              obtain ⟨fs,remainder⟩ := rest
              simp [decodeN,headProof,tailProof] at accepted
              obtain ⟨eqFrames,eqTail⟩ := accepted
              subst frames
              subst tail
              have exactHead := prefix_exact limit input f remaining headProof
              have exactTail := ih remaining fs remainder tailProof
              constructor
              · rw [exactHead.1,exactTail.1,flattenFrames,List.append_assoc]
              · simp [exactTail.2]

def encodeVector (frames : List Frame) : List Byte :=
  le 8 frames.length ++ flattenFrames frames

def decodeVector (limit countLimit : Nat) (input : List Byte) : Option (List Frame) :=
  if 8 ≤ input.length then
    let n := fromLE (input.take 8)
    if n ≤ countLimit then
      match decodeN limit n (input.drop 8) with
      | some (fs,[]) => some fs
      | _ => none
    else none
  else none

theorem vector_roundtrip (limit countLimit : Nat) (frames : List Frame)
    (h : BoundedFrames limit frames) (count : frames.length ≤ countLimit)
    (word : frames.length < 256^8) :
    decodeVector limit countLimit (encodeVector frames) = some frames := by
  have headerTake : (encodeVector frames).take 8 = le 8 frames.length := by
    simpa only [encodeVector,le_length] using
      (List.take_left (l₁:=le 8 frames.length) (l₂:=flattenFrames frames))
  have headerDrop : (encodeVector frames).drop 8 = flattenFrames frames := by
    simpa only [encodeVector,le_length] using
      (List.drop_left (l₁:=le 8 frames.length) (l₂:=flattenFrames frames))
  have headerAvailable : 8 ≤ (encodeVector frames).length := by simp [encodeVector,le_length]
  have rest := ordered_frames_roundtrip limit frames [] h
  simp only [List.append_nil] at rest
  unfold decodeVector
  rw [if_pos headerAvailable]
  simp only [headerTake,headerDrop,from_le_exact _ _ word]
  rw [if_pos count,rest]

theorem vector_trailing_rejected (limit countLimit : Nat) (frames : List Frame)
    (h : BoundedFrames limit frames) (count : frames.length ≤ countLimit)
    (word : frames.length < 256^8) (tail : List Byte) (nonempty : tail ≠ []) :
    decodeVector limit countLimit (encodeVector frames ++ tail) = none := by
  have headerTake : (encodeVector frames ++ tail).take 8 = le 8 frames.length := by
    simpa only [encodeVector,List.append_assoc,le_length] using
      (List.take_left (l₁:=le 8 frames.length) (l₂:=flattenFrames frames++tail))
  have headerDrop : (encodeVector frames ++ tail).drop 8 = flattenFrames frames++tail := by
    simpa only [encodeVector,List.append_assoc,le_length] using
      (List.drop_left (l₁:=le 8 frames.length) (l₂:=flattenFrames frames++tail))
  have headerAvailable : 8 ≤ (encodeVector frames ++ tail).length := by simp [encodeVector,le_length]
  have rest := ordered_frames_roundtrip limit frames tail h
  unfold decodeVector
  rw [if_pos headerAvailable]
  simp only [headerTake,headerDrop,from_le_exact _ _ word]
  rw [if_pos count,rest]
  cases tail with
  | nil => contradiction
  | cons b bs => rfl

theorem vector_exact (limit countLimit : Nat) (input : List Byte) (frames : List Frame)
    (accepted : decodeVector limit countLimit input = some frames) :
    input = encodeVector frames ∧ frames.length ≤ countLimit := by
  by_cases header : 8 ≤ input.length
  · rw [decodeVector,if_pos header] at accepted
    let n := fromLE (input.take 8)
    change (if n ≤ countLimit then
      match decodeN limit n (input.drop 8) with
      | some (fs,[]) => some fs
      | _ => none
      else none) = some frames at accepted
    split at accepted
    · rename_i count
      cases h : decodeN limit n (input.drop 8) with
      | none => simp [h] at accepted
      | some pair =>
          obtain ⟨fs,tail⟩ := pair
          cases tail with
          | cons b bs => simp [h] at accepted
          | nil =>
              simp [h] at accepted
              subst frames
              have exactRest := decodeN_exact limit n (input.drop 8) fs [] h
              have headerLen : (input.take 8).length=8 := by
                simp [List.length_take,Nat.min_eq_left header]
              have exactHeader : le 8 n = input.take 8 := by
                simpa only [headerLen,n] using (le_from_exact (input.take 8))
              constructor
              · calc
                  input = input.take 8 ++ input.drop 8 := (List.take_append_drop 8 input).symm
                  _ = encodeVector fs := by
                    rw [← exactHeader,exactRest.1,encodeVector,exactRest.2,List.append_nil]
              · rw [exactRest.2]
                exact count
    · contradiction
  · rw [decodeVector,if_neg header] at accepted
    contradiction

theorem oversized_count_rejected (limit countLimit : Nat) (input : List Byte)
    (header : 8 ≤ input.length) (tooMany : countLimit < fromLE (input.take 8)) :
    decodeVector limit countLimit input = none := by simp [decodeVector,header,Nat.not_le_of_lt tooMany]

theorem vector_injective (limit countLimit : Nat) (a b : List Frame)
    (ha : BoundedFrames limit a) (ca : a.length ≤ countLimit) (wa : a.length < 256^8)
    (hb : BoundedFrames limit b) (cb : b.length ≤ countLimit) (wb : b.length < 256^8)
    (same : encodeVector a = encodeVector b) : a=b := by
  have eq := congrArg (decodeVector limit countLimit) same
  rw [vector_roundtrip _ _ _ ha ca wa,vector_roundtrip _ _ _ hb cb wb] at eq
  exact Option.some.inj eq

def versionHeader : List Byte := [82,77,1]

def artifact (frames : List Frame) : List Byte := versionHeader ++ encodeVector frames

def decodeArtifact (limit countLimit : Nat) (bytes : List Byte) : Option (List Frame) :=
  if bytes.take versionHeader.length = versionHeader then
    decodeVector limit countLimit (bytes.drop versionHeader.length)
  else none

theorem artifact_roundtrip (limit countLimit : Nat) (frames : List Frame)
    (h : BoundedFrames limit frames) (count : frames.length ≤ countLimit)
    (word : frames.length < 256^8) :
    decodeArtifact limit countLimit (artifact frames) = some frames := by
  simp [decodeArtifact,artifact,vector_roundtrip limit countLimit frames h count word]

theorem artifact_exact (limit countLimit : Nat) (input : List Byte) (frames : List Frame)
    (accepted : decodeArtifact limit countLimit input = some frames) :
    input = artifact frames ∧ frames.length ≤ countLimit := by
  unfold decodeArtifact at accepted
  split at accepted
  · rename_i header
    have body := vector_exact _ _ _ _ accepted
    exact ⟨by
      calc
        input = input.take versionHeader.length ++ input.drop versionHeader.length :=
          (List.take_append_drop versionHeader.length input).symm
        _ = artifact frames := by rw [header,body.1,artifact],
      body.2⟩
  · contradiction

theorem changed_order_distinct (limit countLimit : Nat) (a b : List Frame)
    (ha : BoundedFrames limit a) (ca : a.length ≤ countLimit) (wa : a.length < 256^8)
    (hb : BoundedFrames limit b) (cb : b.length ≤ countLimit) (wb : b.length < 256^8)
    (different : a≠b) : artifact a ≠ artifact b := by
  intro same
  have eq := congrArg (decodeArtifact limit countLimit) same
  rw [artifact_roundtrip _ _ _ ha ca wa,artifact_roundtrip _ _ _ hb cb wb] at eq
  exact different (Option.some.inj eq)

theorem bad_version_rejected (limit countLimit : Nat) (bytes : List Byte)
    (wrong : bytes.take versionHeader.length ≠ versionHeader) :
    decodeArtifact limit countLimit bytes = none := by simp [decodeArtifact,wrong]

-- Structural decode is not semantic admission. This toy predicate requires
-- a "check" field to contain one true marker; a larger proof system needs
-- its own complete traversal and cannot infer that premise from decoding.
def ToyAdmitted (f : Frame) : Prop := f.tag = .check → f.payload = [1]

def falseCheck : Frame := ⟨.check,[0]⟩

theorem structural_not_semantic :
    decodeFrame 10 (encodeFrame falseCheck) = some falseCheck ∧ ¬ ToyAdmitted falseCheck := by
  constructor
  · exact frame_roundtrip 10 falseCheck (by decide) (by decide)
  · intro admitted
    have eq := admitted rfl
    simp [falseCheck] at eq

#print axioms le_length
#print axioms from_le_exact
#print axioms from_le_bound
#print axioms le_from_exact
#print axioms le_injective
#print axioms word64_exact
#print axioms little_endian_fixture
#print axioms tag_roundtrip
#print axioms tag_exact
#print axioms unknown_tag_rejected
#print axioms payload_roundtrip
#print axioms payload_exact
#print axioms prefix_roundtrip
#print axioms prefix_exact
#print axioms frame_roundtrip
#print axioms frame_exact
#print axioms trailing_rejected
#print axioms short_header_rejected
#print axioms truncated_payload_rejected
#print axioms oversized_payload_rejected
#print axioms frame_injective
#print axioms changed_frame_distinct
#print axioms flat_frames_size_bound
#print axioms ordered_frames_roundtrip
#print axioms decodeN_exact
#print axioms vector_roundtrip
#print axioms vector_trailing_rejected
#print axioms vector_exact
#print axioms oversized_count_rejected
#print axioms vector_injective
#print axioms artifact_roundtrip
#print axioms artifact_exact
#print axioms changed_order_distinct
#print axioms bad_version_rejected
#print axioms structural_not_semantic

end CanonicalMirModel
