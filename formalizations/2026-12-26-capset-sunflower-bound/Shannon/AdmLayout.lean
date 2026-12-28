module

public import Mathlib.Data.Nat.BitIndices
public import Shannon.AdmDivided
public import Shannon.AdmPulse

@[expose] public section

/-!
# Placing weighted strings in parity products

The ordinary factors occupy even positions. One optional binary string
occupies odd positions, indexed by its time and the location within the
string. In all joins at least one side has fixed length, so averaging
commutes with every rectangle product and every linear gate.
-/

namespace Shannon.Adm.Partition
open Tensor Region Finset

def pin (t i : ℕ) := 2*Nat.pair t i + 1

def pins (t m : ℕ) := (range m).image (pin t)

lemma pin_injective (t : ℕ) : Function.Injective (pin t) := by
  intro i j h
  have e : Nat.pair t i = Nat.pair t j := by unfold pin at h; omega
  exact (Nat.pair_eq_pair.mp e).2

lemma pins_step (t m : ℕ) : pins t (m+1) = insert (pin t m) (pins t m) := by
  simp [pins,range_add_one]

lemma pin_fresh (t m : ℕ) : pin t m ∉ pins t m := by
  simp [pins,(pin_injective t).eq_iff]

abbrev Timings := ℕ → Pulse.Span

structure Layout where
  mask : ℕ
  tail : Option (ℕ × ℕ)

/-- Compare the two fields directly. This avoids transporting one large
mask expression across an equality while checking a register lookup. -/
instance : DecidableEq Layout := fun s t =>
  decidable_of_iff (s.mask = t.mask ∧ s.tail = t.tail) (by cases s; cases t; simp)

namespace Layout

def plain (k : ℕ) : Layout := ⟨k,none⟩
def slot (i : ℕ) := plain (2^i)
def place (s : Layout) (t j : ℕ) : Layout := ⟨s.mask,some (t,j)⟩
def bits (s : Layout) := s.mask.bitIndices.toFinset
def ordinary (s : Layout) : Mask := s.bits.image (2*·)
def group (s : Layout) (n : ℕ) :=
  match s.tail with
  | none => s.ordinary
  | some (t,_) => s.ordinary ∪ pins t n

def combine (s r : Layout) : Layout :=
  ⟨s.mask ||| r.mask,s.tail.or r.tail⟩

def Separate (s r : Layout) :=
  Disjoint s.bits r.bits ∧ (s.tail = none ∨ r.tail = none)

instance (s r : Layout) : Decidable (Separate s r) :=
  decidable_of_iff (s.mask &&& r.mask = 0 ∧ (s.tail = none ∨ r.tail = none)) (by
    simp [Separate,Finset.disjoint_left,bits,Nat.eq_iff_testBit_eq,Nat.testBit_and])

variable {s r : Layout}

lemma group_slot (i m : ℕ) : (slot i).group m = {2*i} := by
  simp [slot,plain,group,ordinary,bits]

lemma even_pin (s : Layout) (t m : ℕ) : pin t m ∉ s.ordinary := by
  simp only [ordinary,mem_image]
  rintro ⟨i,_,h⟩
  unfold pin at h
  omega

lemma even_pins (s : Layout) (t m : ℕ) : Disjoint s.ordinary (pins t m) := by
  apply disjoint_left.mpr
  intro i hi hm
  obtain ⟨j,_,rfl⟩ := mem_image.mp hm
  exact s.even_pin _ _ hi

lemma ordinary_join (s r : Layout) :
    (s.combine r).ordinary = s.ordinary ∪ r.ordinary := by
  have e : (s.combine r).bits = s.bits ∪ r.bits := by
    ext; simp [bits,combine,Nat.testBit_or]
  rw [ordinary,e,image_union]
  rfl

lemma Separate.disjoint (h : s.Separate r) (m : ℕ) :
    Disjoint (s.group m) (r.group m) := by
  have e : Disjoint s.ordinary r.ordinary := by
    apply disjoint_left.mpr
    intro i h₁ h₂
    obtain ⟨j,hj,e⟩ := mem_image.mp h₁
    obtain ⟨k,hk,f⟩ := mem_image.mp h₂
    exact disjoint_left.mp h.1 hj (by rwa [show j = k by omega])
  rcases h.2 with h|h
  · simp only [group,h]
    cases r.tail
    · exact e
    · exact disjoint_union_right.mpr ⟨e,s.even_pins _ _⟩
  · simp only [group,h]
    cases s.tail
    · exact e
    · exact disjoint_union_left.mpr ⟨e,(r.even_pins _ _).symm⟩

lemma Separate.group (h : s.Separate r) (m : ℕ) :
    (s.combine r).group m = s.group m ∪ r.group m := by
  rcases h.2 with h|h
  · simp only [Layout.group,ordinary_join]
    cases e : r.tail <;> simp [combine,h,e,union_assoc]
  · simp only [Layout.group,ordinary_join]
    cases e : s.tail <;> simp [combine,h,e,union_comm]

def sample (s : Layout) (m : ℕ) := if s.tail = none then 0 else m

lemma group_sample (s : Layout) (m : ℕ) : s.group (s.sample m) = s.group m := by
  cases h : s.tail <;> simp [group,sample,h]

noncomputable section

def average (s : Layout) (u : Timings) (f : ℕ → ℝ) :=
  match s.tail with
  | none => f 0
  | some (t,j) => (u t).avg t j f

lemma average_add (s : Layout) (u : Timings) (f g : ℕ → ℝ) :
    s.average u (fun m => f m+g m) = s.average u f+s.average u g := by
  cases h : s.tail with
  | none => simp [average,h]
  | some p =>
    obtain ⟨t,j⟩ := p
    exact (by simpa only [average,h] using (u t).avg_add t j f g)

lemma average_mul (s : Layout) (u : Timings) (a : ℝ) (f : ℕ → ℝ) :
    s.average u (fun m => a*f m) = a*s.average u f := by
  cases h : s.tail with
  | none => simp [average,h]
  | some p =>
    obtain ⟨t,j⟩ := p
    exact (by simpa only [average,h] using (u t).avg_mul t j a f)

lemma average_zero (s : Layout) (u : Timings) : s.average u (fun _ => 0) = 0 := by
  simpa using s.average_mul u 0 (fun _ => 0)

lemma average_nn (s : Layout) (u : Timings) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ s.average u f := by
  cases h : s.tail with
  | none => simpa only [average,h] using hf 0
  | some p =>
    obtain ⟨t,j⟩ := p
    simpa only [average,h] using (u t).avg_nn t j hf

lemma Separate.product (h : s.Separate r) (u : Timings) (f g : ℕ → ℝ) :
    (s.combine r).average u (fun m => f (s.sample m) * g (r.sample m)) =
      s.average u f * r.average u g := by
  rcases h.2 with h|h
  · cases e : r.tail
    · simp [sample,average,combine,h,e]
    · simp [sample,average,combine,h,e,Pulse.Span.avg_mul]
  · cases e : s.tail
    · simp [sample,average,combine,h,e]
    · simp [sample,average,combine,h,e,mul_comm _ (g 0),Pulse.Span.avg_mul]

lemma average_run (s : Layout) (u : Timings) (D : Bank ℝ) (a : ℕ → ℕ → ℝ)
    (T : Tree) :
    s.average u (fun m => T.run D.real (a m)) =
      T.run D.real (fun j => s.average u (fun m => a m j)) := by
  induction T with
  | leaf => rfl
  | pair b j p q hp hq =>
    simp only [Bank.real] at hp hq
    cases b <;> simp only [Tree.run,Bank.real,Bool.false_eq_true,ite_true,ite_false,
      average_add,average_mul,hp,hq]
  | tri i a b c ha hb hc =>
    simp only [Bank.real] at ha hb hc
    simp only [Tree.run,Bank.real,average_add,average_mul,ha,hb,hc]
  | quad i a b c d ha hb hc hd =>
    simp only [Bank.real,dot4] at ha hb hc hd
    simp only [Tree.run,Bank.real,dot4,average_add,average_mul,ha,hb,hc,hd]

lemma Separate.price (h : s.Separate r) (u : Timings) (D : Bank ℝ)
    (a b : ℕ → ℕ → ℝ) (T : Tree) :
    (s.combine r).average u (fun m => T.run D.real
      (fun j => a j (s.sample m) * b j (r.sample m))) =
      T.run D.real (fun j => s.average u (a j) * r.average u (b j)) := by
  rw [average_run]
  simp_rw [h.product]

end
end Layout

structure World where
  atPoint : Four ℝ → Assignment
  spans : Timings

instance : CoeFun World (fun _ => Four ℝ → Assignment) := ⟨World.atPoint⟩

def IndexedClass (V : Global adm) (u : Timings) (w : Assignment) (s : Layout) (j : ℕ) (x : ℝ) :=
  ∃ f, s.average u f = x ∧ ∀ m, Class V w (s.group m) j (f m)

def DividedAt (V : Global adm) (u : Timings) (w : Assignment) (s : Layout) (x z : ℝ) :=
  ∃ f g, s.average u f = x ∧ s.average u g = z ∧
    ∀ m, Divided V w (s.group m) (f m) (g m)

variable {V : Global adm} {u : Timings} {w : Assignment} {s t : Layout} {i : ℕ} {x z : ℝ}

lemma IndexedClass.zero : IndexedClass V u w s i 0 :=
  ⟨_,s.average_zero u,fun _ => Or.inl rfl⟩

lemma IndexedClass.of_plain (h : s.tail = none) (e : Class V w s.ordinary i x) : IndexedClass V u w s i x := by
  exact ⟨fun _ => x,by simp [Layout.average,h],fun _ => by simpa [Layout.group,h]⟩

lemma IndexedClass.plain (h : IndexedClass V u w s i x) (e : s.tail = none) : Class V w s.ordinary i x := by
  obtain ⟨f,rfl,h⟩ := h
  simpa only [Layout.average,Layout.group,e] using h 0

lemma IndexedClass.start (h : IndexedClass V u w s 1 x) : DividedAt V u w s x 0 := by
  obtain ⟨f,rfl,h⟩ := h
  exact ⟨f,_,rfl,s.average_zero u,fun m => start_divided (h m)⟩

lemma DividedAt.swap (h : DividedAt V u w s x z) : DividedAt V u w s z x := by
  obtain ⟨f,g,rfl,rfl,h⟩ := h
  exact ⟨g,f,rfl,rfl,fun m => (h m).swap⟩

lemma DividedAt.forget (h : DividedAt V u w s x z) : IndexedClass V u w s 1 x := by
  obtain ⟨f,g,rfl,rfl,h⟩ := h
  exact ⟨f,rfl,fun m => (h m).forget⟩

theorem IndexedClass.merge {D : Bank ℝ} {a b : ℕ → ℝ} {T : Tree} (d : s.Separate t)
    (h : Honest V D.real) (ha : ∀ i, IndexedClass V u w s i (a i))
    (hb : ∀ i, IndexedClass V u w t i (b i)) (e : classCheck i T = true) :
    IndexedClass V u w (s.combine t) i (T.run D.real (rectMass a b)) := by
  unfold IndexedClass at ha hb
  choose f hf using ha
  choose g hg using hb
  let F m j := f j (s.sample m)
  let G m j := g j (t.sample m)
  refine ⟨fun m => T.run D.real (rectMass (F m) (G m)),?_,fun m => ?_⟩
  · refine (d.price u D (fun j => f (j/5)) (fun j => g (j%5)) T).trans ?_
    refine congrArg (fun p => T.run D.real p) ?_
    ext j
    exact congrArg₂ (·*·) (hf _).1 (hg _).1
  · rw [d.group]
    refine combine_classes (d.disjoint m) h (fun j => ?_) (fun j => ?_) e
    · simpa only [Layout.group_sample] using (hf j).2 (s.sample m)
    · simpa only [Layout.group_sample] using (hg j).2 (t.sample m)

def InPieces (V : Global adm) (u : Timings) (w : Assignment) (s t : Layout)
    (a : Tr ℝ) (b : Four ℝ) :=
  ∃ (X : ℕ → Tr ℝ) (Y : ℕ → Four ℝ),
    (∀ j, s.average u (fun m => vec (X m) j) = vec a j) ∧
    (∀ j, t.average u (fun m => (Y m).vec j) = b.vec j) ∧
    (∀ m, Block V (space w (s.group m)) (colour (s.group m)) (X m)) ∧
    ∀ m, Split V w (t.group m) (Y m)

lemma InPieces.of {a : Tr ℝ} {b : Four ℝ}
    (h₁ : IndexedClass V u w s 0 a.a) (h₂ : IndexedClass V u w s 1 a.b) (h₃ : IndexedClass V u w s 2 a.c)
    (h₄ : IndexedClass V u w t 0 b.a) (h₅ : IndexedClass V u w t 2 b.c) (h₆ : DividedAt V u w t b.b b.d) :
    InPieces V u w s t a b := by
  obtain ⟨f,hf,ef⟩ := h₁
  obtain ⟨g,hg,eg⟩ := h₂
  obtain ⟨k,hk,ek⟩ := h₃
  obtain ⟨r,hr,er⟩ := h₄
  obtain ⟨p,hp,ep⟩ := h₅
  obtain ⟨q,l,hq,hl,eq⟩ := h₆
  exact ⟨fun m => ⟨f m,g m,k m⟩,fun m => ⟨r m,q m,p m,l m⟩,
    by intro j; fin_cases j; exact hf; exact hg; exact hk,
    by intro j; fin_cases j; exact hr; exact hq; exact hp; exact hl,
    fun m => (ef m).block (eg m) (ek m),fun m => ⟨er m,ep m,eq m⟩⟩

lemma InPieces.realize {D : Bank ℝ} {a : Tr ℝ} {b : Four ℝ}
    (h : InPieces V u w s t a b) (d : s.Separate t) :
    ∃ (X : ℕ → Tr ℝ) (Y : ℕ → Four ℝ),
      (∀ m, Block V (space w (s.group m)) (colour (s.group m)) (X m)) ∧
      (∀ m, Split V w (t.group m) (Y m)) ∧
      ∀ T : Tree, (s.combine t).average u (fun m => T.run D.real (splitMass (X m) (Y m))) =
        T.run D.real (splitMass a b) := by
  obtain ⟨X,Y,hx,hy,h₁,h₂⟩ := h
  refine ⟨fun m => X (s.sample m),fun m => Y (t.sample m),fun m => ?_,fun m => ?_,fun T => ?_⟩
  · simpa only [Layout.group_sample] using h₁ (s.sample m)
  · simpa only [Layout.group_sample] using h₂ (t.sample m)
  · refine (d.price u D (fun j m => vec (X m) (splitIndex j).1)
      (fun j m => (Y m).vec (splitIndex j).2) T).trans ?_
    refine congrArg (fun p => T.run D.real p) ?_
    ext j
    exact congrArg₂ (·*·) (hx _) (hy _)

theorem InPieces.pair {D : Bank ℝ} {a : Tr ℝ} {b : Four ℝ} {T U : Tree}
    (h : InPieces V u w s t a b) (d : s.Separate t) (hD : Honest V D.real)
    (ht : cutCheck T [1] = true) (hu : cutCheck U [3] = true) :
    DividedAt V u w (s.combine t) (T.run D.real (splitMass a b)) (U.run D.real (splitMass a b)) := by
  obtain ⟨X,Y,hx,hy,f⟩ := h.realize (D := D) d
  refine ⟨_,_,f T,f U,fun m => ?_⟩
  rw [d.group]
  exact pair_cut (d.disjoint m) hD (hx m) (hy m) ht hu

theorem InPieces.plus {D : Bank ℝ} {a : Tr ℝ} {b : Four ℝ} {T : Tree}
    (h : InPieces V u w s t a b) (d : s.Separate t) (hD : Honest V D.real)
    (ht : cutCheck T [0,1] = true) :
    IndexedClass V u w (s.combine t) 3 (T.run D.real (splitMass a b)) := by
  obtain ⟨X,Y,hx,hy,f⟩ := h.realize (D := D) d
  refine ⟨_,f T,fun m => ?_⟩
  rw [d.group]
  exact with_zero (d.disjoint m) hD (hx m) (hy m) ht

end Shannon.Adm.Partition
