module

public import CompleteGraph.Tilt.Masks

@[expose] public section

/-!
# A valuation at a variable binary weight

The contact table, selectors and log arithmetic are those of
Shannon.Flower.Wide. As in FlowerPanel, the first eight entries are
reserved. Entry 0 is now the weighted shell, entry 3 is S(t,1)
and entry 7 is t. The remaining entries are unchanged.
-/

namespace Shannon.Complete.Tilt
open Tensor Target Flower Flower.Wide Flower.Stream

structure Frame (b : Book) where
  t : ℝ
  low : 1 ≤ t
  high : t ≤ 2
  V : Global (Binary.sun t)
  level : ℕ
  saved : ℕ → ℝ
  x : ℕ → (g : Kind) → g.Index → ℝ
  law : ∀ i g, Contact (g.model.price V) (b.freq i g) (x i g)

namespace Frame

noncomputable def make (b : Book) {t : ℝ} (V : Global (Binary.sun t)) (l : 1 ≤ t) (u : t ≤ 2) :
    Frame b := by
  have e (i : ℕ) (k : Kind) := (k.model.contactLaws V).exists_contact
    (p := b.freq i k) (fun j => (b.freq_pos i k j).le) (b.sum_freq i k)
  exact ⟨t,l,u,V,0,fun _ => 0,fun i k => (e i k).choose,fun i k => (e i k).choose_spec⟩

noncomputable section
variable {b : Book} (M : Frame b)

lemma xp (i : ℕ) (g : Kind) (j : g.Index) : 0 < M.x i g j :=
  (b.freq_pos i g j).trans_le ((M.law i g).le j)

lemma xu (i : ℕ) (g : Kind) (j : g.Index) : M.x i g j ≤ 1 :=
  (g.model.lower M.V (M.x i g) j).trans_eq (M.law i g).unit

lemma lowerU : 1 ≤ A M.V 1 1 1 := signed.lower M.V ![1,1,1] 0
lemma tpos : 0 < M.t := zero_lt_one.trans_le M.low
lemma lowerS : 1 ≤ S M.V M.t 1 := s_right M.V _ _
lemma upperS : S M.V M.t 1 ≤ 3 := by
  have h := ordered.upper M.V (w := ![M.t,1]) (by
    intro i
    fin_cases i
    · exact M.tpos.le
    · exact zero_le_one)
  refine h.trans ?_
  simp [Fin.sum_univ_two]
  linarith [M.high]

def entry (g : Kind) (j : ℕ) : g.Index := Fin.ofNat g.size j

def coord : ℕ → ℝ
  | 0 => (shell M.V M.t)
  | 1 => (Mask.Q M.V)
  | 2 => A M.V 1 1 1
  | 3 => S M.V M.t 1
  | 4 => (Mask.B M.V)
  | 5 => (Mask.W M.V)
  | 6 => (Mask.G M.V)
  | 7 => M.t
  | i+8 =>
    let j := i/4
    let k := b.kind j
    M.x j k (entry k (i%4))

def delta : Wallet := ⟨fun i => Real.log (M.coord i),M.level,M.saved⟩

def extend (r : ℝ) : Frame b :=
  { M with level := M.level+1, saved := fun i => if i = M.level then r else M.saved i }

private lemma block_range {T : Graph} (V : Global T) (l : List ℕ) (h : l ≠ []) (e : l.length ≤ 256) :
    1/5000000000000000000 ≤ V.val (Mask.block l h) ∧ V.val (Mask.block l h) ≤ 256 := by
  obtain ⟨ha,hb⟩ := Mask.bounds V h
  exact ⟨(by norm_num : (1:ℝ)/5000000000000000000 ≤ 1).trans ha,
    hb.trans (by exact_mod_cast e)⟩

lemma range (i : ℕ) : 1/5000000000000000000 ≤ M.coord i ∧ M.coord i ≤ 256 := by
  match i with
  | 0 =>
    rw [coord]
    exact ⟨(by norm_num : (1:ℝ)/5000000000000000000 ≤ 1).trans
           (bounds M.V M.low M.high).1,(bounds M.V M.low M.high).2⟩
  | 1 => exact block_range M.V Mask.even (by decide) (by decide)
  | 2 => rw [coord]; constructor <;> linarith [M.lowerU,A_total M.V]
  | 3 => rw [coord]; constructor <;> linarith [M.lowerS,M.upperS]
  | 4 => exact block_range M.V Mask.five (by decide) (by decide)
  | 5 => exact block_range M.V Mask.four (by decide) (by decide)
  | 6 => exact block_range M.V Mask.side (by decide) (by decide)
  | 7 => rw [coord]; constructor <;> linarith [M.low,M.high]
  | i+8 =>
    rw [coord]
    exact ⟨(b.freq_low _ _ _).trans ((M.law _ _).le _),(M.xu _ _ _).trans (by norm_num)⟩

abbrev L := Quote.Valid M.delta

lemma direct (i : ℕ) : M.L (b.point i) (M.coord i) :=
  (Quote.valid_key (x := M.delta) (i := i) (u := M.coord i)
    (by linarith [(M.range i).1]) rfl).1

lemma inverse (i : ℕ) : M.L (b.inv i) (M.coord i)⁻¹ :=
  (Quote.valid_key (x := M.delta) (i := i) (u := M.coord i)
    (by linarith [(M.range i).1]) rfl).2

lemma coord_slot (i : ℕ) (g : Kind) (h : b.kind i = g) (j : g.Index) :
    M.coord (b.slot i g j) = M.x i g j := by
  have tie : M.x i g (b.representative i g j) = M.x i g j := by
    unfold Book.representative
    split
    next he =>
      exact Kind.tied (M.law i g) (b.freq_pos i g) (b.sum_freq i g) (by
        simp only [Book.freq,he.1])
    · rfl
  have hk : g.size ≤ 4 := by cases g <;> decide
  rw [← tie]
  let l := b.representative i g j
  have hl : l.val < 4 := l.isLt.trans_le hk
  rw [Book.slot,coord]
  rw [show (4*i+l.val)/4 = i by omega,show (4*i+l.val)%4 = l.val by omega]
  subst g
  have e : entry (b.kind i) l.val = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
  rw [e]

lemma point (i : ℕ) (g : Kind) (j : g.Index) : M.L (b.atPoint i g j) (M.x i g j) := by
  unfold Book.atPoint
  split
  next h => simpa only [M.coord_slot i g h j] using M.direct (b.slot i g j)
  · exact (M.xp i g j).le

lemma coeff (i : ℕ) (g : Kind) (j : g.Index) :
    M.L (b.coeff i g j) (b.freq i g j / M.x i g j) := by
  unfold Book.coeff
  split
  next h =>
    rw [div_eq_mul_inv]
    refine (Quote.Valid.ratio (b.total_pos i g)).mul ?_
    simpa only [M.coord_slot i g h j] using M.inverse (b.slot i g j)
  · exact (div_pos (b.freq_pos i g j) (M.xp i g j)).le

lemma mark : M.L (b.point 7) M.t := M.direct 7

end
end Frame

lemma Frame.bounded {b : Book} (M : Frame b) (i : ℕ) : |M.delta.price i| ≤ (radius:ℝ) := by
  obtain ⟨h,g⟩ := M.range i
  have hp : 0 < M.coord i := lt_of_lt_of_le (by norm_num) h
  have e : (2:ℝ)^radius ≤ Real.exp (radius:ℝ) := by
    have d : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa using (pow_le_pow_left₀ (by norm_num) d radius).trans_eq
      (Real.exp_nat_mul 1 radius).symm
  change |Real.log (M.coord i)| ≤ _
  rw [abs_le,neg_le,← Real.log_inv,Real.log_le_iff_le_exp (inv_pos.mpr hp),
    Real.log_le_iff_le_exp hp]
  refine ⟨le_trans ?_ e, g.trans ((by norm_num [radius] : (256:ℝ) ≤ 2^radius).trans e)⟩
  rw [inv_le_comm₀ hp (by positivity)]
  exact le_trans (by norm_num [radius]) h


namespace Frame
variable {b : Book} (M : Frame b)

lemma form (g : Kind) (c : ℕ) {a : g.Index → Quote} {u : g.Index → ℝ}
    (h : ∀ j, M.L (a j) (u j)) : M.L (b.form g c a) (g.model.price M.V u) := by
  have e := Kind.contact_order (M.law (c/2) g) (side c)
  have d := e.support u (fun i => (h i).nonneg)
  refine Quote.Valid.mono ?_ d
  refine collect_sum (L := M.L) (fun x y => x.add y) ?_
  intro j
  simpa only [Function.comp_apply,div_mul_eq_mul_div] using
    (M.coeff (c/2) g (g.order (side c) j)).mul (h j)

lemma compare (i : ℕ) (g : Kind) (c : ℕ) :
    M.L (b.compare i g c) 1 := (M.form g c (M.point i g)).mono (M.law i g).unit.le

lemma coeff_le (i : ℕ) (g : Kind) (j : g.Index) : M.L (b.coeff i g j) 1 :=
  (M.coeff i g j).mono (div_le_one_of_le₀ ((M.law _ _).le j) (M.xp _ _ j).le)

lemma point_le (i : ℕ) (g : Kind) (j : g.Index) : M.L (b.atPoint i g j) 1 :=
  (M.point i g j).mono (M.xu _ _ j)

private lemma opposite {T : Graph} (V : Global T) : A V 0 1 1 ≤ 1 := by
  conv_rhs => rw [← Binary.atom_price V 1 zero_lt_one]
  refine signed.of_active V _ (fun _ => ()) ?_ ?_
  · have hn (i : {i // (0 : ℝ) < ![0,1,1] i}) : i.val ≠ 0 := by
      intro e
      have j := i.property
      rw [e] at j
      exact lt_irrefl _ j
    exact fun i j k _ => .inr (.inl ⟨hn i,hn j,hn k⟩)
  · rintro ⟨i,h⟩
    fin_cases i
    · exact (lt_irrefl _ h).elim
    · rfl
    · rfl

lemma complete (i : ℕ) : M.L (b.complete i) 1 := by
  refine Quote.Valid.mono (M.form .tri (2*i) (u := ![0,1,1]) ?_) (opposite M.V)
  change ∀ j : Fin 3, M.L (![.idle,1,1] j) (![0,1,1] j)
  intro j
  fin_cases j
  · exact (le_refl (0:ℝ))
  · exact Quote.Valid.one
  · exact Quote.Valid.one


variable {a d e f : Quote} {x y z w : ℝ}

lemma zero : M.L .idle 0 := le_rfl (a := (0:ℝ))
lemma one : M.L 1 1 := Quote.Valid.one
lemma two : M.L 2 2 := by
  change Quote.Valid M.delta (Quote.ratio 2 1) 2
  simpa only [Nat.cast_ofNat] using Quote.Valid.num (x := M.delta) 2
lemma three : M.L 3 3 := by
  change Quote.Valid M.delta (Quote.ratio 3 1) 3
  simpa only [Nat.cast_ofNat] using Quote.Valid.num (x := M.delta) 3
lemma four : M.L 4 4 := by
  change Quote.Valid M.delta (Quote.ratio 4 1) 4
  simpa only [Nat.cast_ofNat] using Quote.Valid.num (x := M.delta) 4
lemma five : M.L 5 5 := by
  change Quote.Valid M.delta (Quote.ratio 5 1) 5
  simpa only [Nat.cast_ofNat] using Quote.Valid.num (x := M.delta) 5
lemma six : M.L 6 6 := by
  change Quote.Valid M.delta (Quote.ratio 6 1) 6
  simpa only [Nat.cast_ofNat] using Quote.Valid.num (x := M.delta) 6
lemma ten : M.L 10 10 := by
  change Quote.Valid M.delta (Quote.ratio 10 1) 10
  simpa only [Nat.cast_ofNat] using Quote.Valid.num (x := M.delta) 10

lemma plus (ha : M.L a x) (hd : M.L d y) : M.L (a+d) (x+y) := ha.add hd
lemma mul (ha : M.L a x) (hd : M.L d y) : M.L (a*d) (x*y) := ha.mul hd

lemma sun (k : ℕ) (ha : M.L a x) (hd : M.L d y) :
    M.L (b.sun k a d) (S M.V x y) := by
  unfold Book.sun
  split
  · exact ha.mono (ordered.lower M.V ![x,y] 0)
  split
  · exact hd.mono (ordered.lower M.V ![x,y] 1)
  refine M.form .bin _ (u := ![x,y]) ?_
  change ∀ i : Fin 2, M.L (![a,d] i) (![x,y] i)
  intro i
  fin_cases i <;> assumption

lemma tri (k : ℕ) (ha : M.L a x) (hd : M.L d y) (he : M.L e z) :
    M.L (b.tri k a d e) (A M.V x y z) := by
  refine M.form .tri k (u := ![x,y,z]) ?_
  change ∀ i : Fin 3, M.L (![a,d,e] i) (![x,y,z] i)
  intro i
  fin_cases i <;> assumption

lemma house (k : ℕ) (ha : M.L a x) (hd : M.L d y) (he : M.L e z) (hf : M.L f w) :
    M.L (b.house k a d e f) (House M.V x y z w) := by
  refine M.form .shell k (u := ![x,y,z,w]) ?_
  change ∀ i : Fin 4, M.L (![a,d,e,f] i) (![x,y,z,w] i)
  intro i
  fin_cases i <;> assumption


end Frame

end Shannon.Complete.Tilt
