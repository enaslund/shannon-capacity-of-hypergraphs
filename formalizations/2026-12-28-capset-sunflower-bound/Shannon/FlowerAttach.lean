module

public import Shannon.FlowerRecord

@[expose] public section

/-! # Starting instructions and joint pivots -/

namespace Shannon.Flower.Wide.Parity

@[simp] lemma bits_one (i : ℕ) : bits (2^i) = {i} := by simpa using bits_add 0 i

def initial (b : Book) (q : Table) (i k : ℕ) (d : Bool) : Record :=
  if (q i).kind = .tri ∨ (q i).kind = .shell then
    ⟨2^i,0,d,(q i).value 0,start b k (q i).kind d (q i).value⟩
  else empty

def attach (b : Book) (q : Table) (i j k l : ℕ) (f d : Bool) : Record :=
  if i ≠ j ∧ (q i).kind = .bin ∧ (q j).kind = .shell ∧ (f → mark i ≠ 0) then
    ⟨2^j ||| 2^i,mode f,d,(q j).value 0,
      once b k l f d ((q i).value 0) (q j).value⟩
  else empty

def attachTwo (b : Book) (q : Table) (i j h k l m n : ℕ) (f d : Bool) : Record :=
  if i ≠ j ∧ i ≠ h ∧ j ≠ h ∧ (q i).kind = .bin ∧ (q j).kind = .bin ∧
      (q h).kind = .shell ∧ mark i = 0 ∧ (f → mark j ≠ 0) then
    ⟨2^h ||| 2^j ||| 2^i,mode f,d,(q h).value 0,
      twice b k l m n f d ((q i).value 0) ((q j).value 0) (q h).value⟩
  else empty

def joint (b : Book) (q : Table) (i j k l m n u v : ℕ)
    (f split : Bool) (r s : Record) : Record :=
  if i ≠ j ∧ unused r.mask i ∧ unused r.mask j ∧ (q i).kind = .bin ∧
      (q j).kind = .shell ∧ clear r.mask ∧ (f → mark i ≠ 0) then
    ⟨r.mask ||| 2^j ||| 2^i,mode f,false,(q j).value 0*r.origin,
      tagged b k l m n u v f split ((q i).value 0) (q j).value r.origin
        (r.arm r.mask 0 false) (s.arm r.mask 0 true)⟩
  else empty

namespace Valid
variable {b : Book} {M : Panel b} {q : Table} {H : World M q} {r s : Record}

lemma initial (i k : ℕ) (d : Bool) : Valid H (initial b q i k d) := by
  unfold Parity.initial
  split
  next hg =>
    simp only [Valid,bits_one]
    exact ⟨H.site_center (by rcases hg with e|e <;> rw [e] <;> rfl),H.start_arm k d hg⟩
  · exact Valid.empty

lemma attach (i j k l : ℕ) (f d : Bool) : Valid H (attach b q i j k l f d) := by
  unfold Parity.attach
  split
  next e =>
    obtain ⟨ne,hb,hg,he⟩ := e
    have hi : i ∉ ({j} : Area) := by simpa
    simp only [Valid,bits_add,bits_one]
    exact ⟨H.stay_center hi hb (H.site_center (by rw [hg]; rfl)),H.once_arm k l f d hi hb hg he⟩
  · exact Valid.empty

lemma attachTwo (i j h k l m n : ℕ) (f d : Bool) :
    Valid H (attachTwo b q i j h k l m n f d) := by
  unfold Parity.attachTwo
  split
  next e =>
    obtain ⟨a,c,g,ht,hr,hg,ho,he⟩ := e
    have hj : j ∉ ({h} : Area) := by simpa
    have hi : i ∉ insert j ({h} : Area) := by simp [a,c]
    simp only [Valid,bits_add,bits_one]
    exact ⟨H.stay_center hi ht (H.stay_center hj hr (H.site_center (by rw [hg]; rfl))),
      H.twice_arm k l m n f d hi hj ht hr hg ho he⟩
  · exact Valid.empty

lemma joint (a : Valid H r) (g : Valid H s) (i j k l m n u v : ℕ)
    (f split : Bool) :
    Valid H (joint b q i j k l m n u v f split r s) := by
  unfold Parity.joint
  split
  next e =>
    obtain ⟨ne,x,y,ht,hg,hs,he⟩ := e
    have hi : i ∉ insert j (bits r.mask) := by simp [ne,fresh x]
    have hj := fresh y
    simp only [Valid,bits_add]
    exact ⟨H.stay_center hi ht (H.to_center hj (by rw [hg]; rfl) a.1),
      H.tagged_arm k l m n u v f split hi hj ht hg (quiet hs) he a.1 (a.arm _ _ _) (g.arm _ _ _)⟩
  · exact Valid.empty

end Valid
end Shannon.Flower.Wide.Parity
