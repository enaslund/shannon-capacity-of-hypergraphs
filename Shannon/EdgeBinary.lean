module

public import Shannon.AdmContact
public import Shannon.Region

@[expose] public section

/-!
# Ordered contacts at the capset valuation

The two-letter contacts supply the coefficients used to evaluate binary
splits. A binary square gives a second family of comparisons between
contacts by appending the cells 10 and 11 in order.
-/

namespace Shannon.Edge

open Tensor Target

abbrev Grid := List ℕ
def base : ℕ := 10^10
def freq (g : Grid) (i : ℕ) := min (base-1) (max 1 g[i]?.getD 0)
def comp (g : Grid) (i : ℕ) := base - freq g i

noncomputable section
def p (g : Grid) (i : ℕ) := (freq g i : ℝ) / base
def q (g : Grid) (i : ℕ) := (comp g i : ℝ) / base

lemma freq_pos (g : Grid) (i : ℕ) : 0 < freq g i :=
  lt_min (by decide) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
lemma freq_lt (g : Grid) (i : ℕ) : freq g i < base :=
  (min_le_left _ _).trans_lt (by decide)
lemma comp_pos (g : Grid) (i : ℕ) : 0 < comp g i := Nat.sub_pos_of_lt (freq_lt g i)
lemma p_pos (g : Grid) (i : ℕ) : 0 < p g i :=
  div_pos (Nat.cast_pos.mpr (freq_pos g i)) (by norm_num [base])
lemma q_pos (g : Grid) (i : ℕ) : 0 < q g i :=
  div_pos (Nat.cast_pos.mpr (comp_pos g i)) (by norm_num [base])
lemma total (g : Grid) (i : ℕ) : p g i + q g i = 1 := by
  rw [p,q,comp,← add_div,← Nat.cast_add,Nat.add_sub_of_le (freq_lt g i).le,
    div_self (by norm_num [base])]

structure Contacts (V : Global cap) (g : Grid) where
  X : ℕ → ℝ
  Y : ℕ → ℝ
  lowX : ∀ i, p g i ≤ X i
  lowY : ∀ i, q g i ≤ Y i
  exact : ∀ i, S V (X i) (Y i) = 1
  support : ∀ i a b, 0 ≤ a → 0 ≤ b → p g i / X i * a + q g i / Y i * b ≤ S V a b

variable {V : Global cap} {g : Grid}

theorem obtain_contacts (V : Global cap) (g : Grid) : Nonempty (Contacts V g) := by
  have L : ContactLaws (ordered.price V) := by
    refine ⟨fun x hx i => (half_le_self (hx i)).trans (ordered.lower V _ _),
      fun _ => ordered.upper V,fun _ _ _ _ _ hu hv ha hb h => ordered.mix V hu hv ha hb h⟩
  have ex (i : ℕ) : ∃ x, Contact (ordered.price V) ![p g i,q g i] x :=
    L.exists_contact (by intro j; fin_cases j <;> simp [(p_pos g i).le,(q_pos g i).le])
      (by simpa [Fin.sum_univ_succ] using total g i)
  choose x hx using ex
  refine ⟨⟨fun i => x i 0,fun i => x i 1,fun i => (hx i).le 0,fun i => (hx i).le 1,
    ?_,?_⟩⟩
  · intro i
    have he : ![x i 0,x i 1] = x i := by funext j; fin_cases j <;> rfl
    rw [S,he,(hx i).unit]
  · intro i a b ha hb
    simpa [Fin.sum_univ_succ,S,div_mul_eq_mul_div] using
      (hx i).support ![a,b] (by intro j; fin_cases j <;> assumption)

namespace Contacts
variable (d : Contacts V g)

lemma xp (i : ℕ) : 0 < d.X i := (p_pos g i).trans_le (d.lowX i)
lemma yp (i : ℕ) : 0 < d.Y i := (q_pos g i).trans_le (d.lowY i)
lemma xle (i : ℕ) : d.X i ≤ 1 :=
  (ordered.lower V ![d.X i,d.Y i] 0).trans (d.exact i).le
lemma yle (i : ℕ) : d.Y i ≤ 1 :=
  (ordered.lower V ![d.X i,d.Y i] 1).trans (d.exact i).le

def graph (i : ℕ) := ordered.graph ![d.X i,d.Y i] ⟨0,d.xp i⟩

lemma graph_price (i : ℕ) : V.val (d.graph i) = 1 :=
  (ordered.eq V (w := ![d.X i,d.Y i]) ⟨0,d.xp i⟩).symm.trans (d.exact i)

lemma compare (i j : ℕ) :
    p g i / d.X i * d.X j + q g i / d.Y i * d.Y j ≤ 1 :=
  (d.support i _ _ (d.xp j).le (d.yp j).le).trans (d.exact j).le

lemma line (i : ℕ) :
    p g i / d.X i * 2 + q g i / d.Y i * 1 ≤ capacity C3 :=
  (d.support i _ _ (by norm_num) zero_le_one).trans (two V)

private lemma sun_pair {X Y : Graph} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : a ≤ V.val X) (hy : b ≤ V.val Y) :
    S V a b ≤ V.val (Signed.pair true X Y) := by
  have hv := Binary.value V (a := a) (b := b) hb
    (g := Signed.sun a.toNNReal b.toNNReal (Real.toNNReal_pos.mpr ha)) rfl
  rw [ordered_value V a b hb,← hv]
  exact V.sun_pair (by rwa [Real.coe_toNNReal _ ha.le]) (by rwa [Real.coe_toNNReal _ hb.le])

private abbrev Cells := (Fin 2 ⊕ Unit) ⊕ Unit

private def address : Cells → Fin 2 × Fin 2
  | .inl (.inl j) => (0,j)
  | .inl (.inr _) => (1,0)
  | .inr _ => (1,1)

set_option maxHeartbeats 750000 in
private lemma square_reading (i j : ℕ) :
    S V (S V (d.X i) (d.Y i*d.X j)) (d.Y i*d.Y j) ≤ 1 := by
  let X := Signed.product (Binary.atom (d.X i) (d.xp i)) (d.graph j)
  let Y := Binary.atom (d.Y i*d.X j) (mul_pos (d.yp i) (d.xp j))
  let Z := Binary.atom (d.Y i*d.Y j) (mul_pos (d.yp i) (d.yp j))
  let T := Signed.pair true (Signed.pair true X Y) Z
  let P := Signed.product (d.graph i) (d.graph j)
  have hx : d.X i ≤ V.val X := by
    rw [V.multiply _ _ X rfl,Binary.atom_price,graph_price,mul_one]
  have hy : d.Y i*d.X j ≤ V.val Y := (Binary.atom_price V _ _).ge
  have hz : d.Y i*d.Y j ≤ V.val Z := (Binary.atom_price V _ _).ge
  have h₁ := sun_pair (d.xp i) (mul_pos (d.yp i) (d.xp j)) hx hy
  have hp : 0 < S V (d.X i) (d.Y i*d.X j) :=
    (d.xp i).trans_le (ordered.lower V ![d.X i,d.Y i*d.X j] 0)
  have h₂ := sun_pair hp (mul_pos (d.yp i) (d.yp j)) h₁ hz
  have hP : V.val P = 1 := by
    rw [V.multiply _ _ P rfl,d.graph_price,d.graph_price,mul_one]
  refine h₂.trans ((V.transport T P ?_).trans hP.le)
  refine ⟨fun x => address (Sum.map (Sum.map Prod.snd id) id x),?_,?_⟩
  · rintro ((⟨_,r⟩|⟨⟩)|⟨⟩) ((⟨_,s⟩|⟨⟩)|⟨⟩) ((⟨_,t⟩|⟨⟩)|⟨⟩) <;>
      try (change Fin 2 at r; fin_cases r)
    all_goals try (change Fin 2 at s; fin_cases s)
    all_goals try (change Fin 2 at t; fin_cases t)
    all_goals simp [X,Y,Z,P,T,address,Sum.map,Sum.elim,graph,Signed.pair,Signed.product,
      Binary.atom,Weighted.pair,Weighted.prod,Weighted.atom,Model.graph,ordered,S2]
  · rintro ((⟨_,r⟩|_)|_)
    · rfl
    · exact (Real.toNNReal_mul (d.yp i).le).symm
    · exact (Real.toNNReal_mul (d.yp i).le).symm

lemma order (outer inner i j : ℕ) :
    p g outer / d.X outer * (p g inner / d.X inner * d.X i +
      q g inner / d.Y inner * (d.Y i * d.X j)) +
    q g outer / d.Y outer * (d.Y i * d.Y j) ≤ 1 := by
  have he := d.support inner _ _ (d.xp i).le (mul_pos (d.yp i) (d.xp j)).le
  have hpos : 0 ≤ S V (d.X i) (d.Y i*d.X j) := ordered.nonneg V _
  have ho := d.support outer _ _ hpos (mul_pos (d.yp i) (d.yp j)).le
  exact (add_le_add (mul_le_mul_of_nonneg_left he
    (div_nonneg (p_pos g outer).le (d.xp outer).le)) le_rfl).trans
      (ho.trans (d.square_reading i j))

end Contacts
end
end Shannon.Edge
