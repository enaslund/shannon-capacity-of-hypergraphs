module

public import Shannon.CrownClasses

@[expose] public section

/-!
# The one-tip class sum

At a step we apply the independent selection to the marginal benefit
of keeping one more leaf, summed over the remaining stars. This gives
the binomial recurrence without any independence assumption between
different stars.
-/

noncomputable section
namespace Shannon.Layer.Crown
open Tensor Target Active.Selection
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def avg (a b : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => f j
  | n+1, j => a * avg a b f n j + b * avg a b f n (j+1)

variable {a b : ℝ} {f : ℕ → ℝ}

lemma avg_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ∀ i, 0 ≤ f i) (n j : ℕ) :
    0 ≤ avg a b f n j := by
  induction n generalizing j with
  | zero => exact hf _
  | succ n ih => exact add_nonneg (mul_nonneg ha (ih j)) (mul_nonneg hb (ih (j+1)))

lemma avg_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : Monotone f) (n : ℕ) :
    Monotone (avg a b f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact fun _ _ e => add_le_add (mul_le_mul_of_nonneg_left (ih e) ha)
      (mul_le_mul_of_nonneg_left (ih (Nat.succ_le_succ e)) hb)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι} {R : Table ι}
    {D : Finset ι} {V : Global cap} {w : Point ι → ℝ} {u : Fin 3}

def rate (t : Axial.Contact V) := t.p * (29296/100000)
def base (t : Axial.Contact V) := (1-t.p) / t.y

lemma rate0 (t : Axial.Contact V) : 0 ≤ rate t := mul_nonneg t.p_pos.le (by norm_num)
lemma rate1 (t : Axial.Contact V) : 0 ≤ 1 - rate t :=
  sub_nonneg.mpr ((mul_le_of_le_one_right t.p_pos.le (by norm_num : (29296:ℝ)/100000 ≤ 1)).trans
    t.p_lt.le)
lemma base0 (t : Axial.Contact V) : 0 ≤ base t := div_nonneg t.other.le t.yp.le

variable (t : Axial.Contact V) (g : Word ι → ℕ → ℝ)

def val (P : Classes ι) (R : Table ι) (c : Word ι) :=
  avg (1-rate t) (rate t) (g c) (pending P c).card (kept R c).card

def total (u : Fin 3) (P : Classes ι) (R : Table ι) :=
  ∑ c ∈ centers u P, val t g P R c

def gain (P : Classes ι) (R : Table ι) (c : Word ι) :=
  avg (1-rate t) (rate t) (g c) (pending P c).card ((kept R c).card + 1) - val t g P R c

private lemma resolve (p : Least P D) (d : D ∈ P) (u : Fin 3) :
    total t g u P R =
    (∑ c ∈ centers u {D}, g c (kept R c).card) + total t g u (P.erase D) R +
      rate t * ∑ c ∈ (centers u (P.erase D)).filter (fun c => D ∈ masks c),
        gain t g (P.erase D) R c := by
  have eq : centers u P = centers u {D} ∪ centers u (P.erase D) := by
    ext c
    simp only [center_mem,Finset.mem_singleton,Finset.mem_union,Finset.mem_erase]
    by_cases p : level c = D <;> simp [p,d]
  have dis : Disjoint (centers u {D}) (centers u (P.erase D)) := by
    apply Finset.disjoint_left.mpr
    intro c hc h
    exact (Finset.mem_erase.mp (center_mem.mp h).2).1 (Finset.mem_singleton.mp (center_mem.mp hc).2)
  have zero (c) (hc : c ∈ centers u {D}) : val t g P R c = g c (kept R c).card := by
    have e : pending P c = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro E he
      obtain ⟨he,hp⟩ := Finset.mem_inter.mp he
      have eq := Finset.mem_singleton.mp (center_mem.mp hc).2
      exact (Finset.card_lt_card (small he)).not_ge (eq.symm ▸ p _ hp)
    rw [val,e,Finset.card_empty,avg]
  unfold total
  rw [eq,Finset.sum_union dis,Finset.sum_congr rfl zero,Finset.mul_sum,Finset.sum_filter]
  have q (c : Word ι) :
      val t g P R c = val t g (P.erase D) R c +
        if D ∈ masks c then rate t * gain t g (P.erase D) R c else 0 := by
    by_cases p : D ∈ masks c
    · have e : pending P c = insert D (pending (P.erase D) c) := by
        ext E
        by_cases l : E = D <;> simp [pending,l,d,p]
      have k : D ∉ pending (P.erase D) c := by simp [pending]
      rw [ite_eq_left p,gain,val,e,Finset.card_insert_of_notMem k,avg]
      unfold val
      ring
    · have e : pending P c = pending (P.erase D) c := by
        ext E
        by_cases l : E = D <;> simp [pending,l,p]
      simp [val,p,e]
  have e := Finset.sum_congr (s₁ := centers u (P.erase D)) rfl (fun c _ => q c)
  rw [Finset.sum_add_distrib] at e
  rw [e]
  ring

private lemma update (h : Ready P R) (d : D ∈ P)
    {U : Finset (Word ι)} (hs : U ⊆ (centers u (P.erase D)).filter (fun c => D ∈ masks c)) :
    total t g u (P.erase D) (Function.update R D U) =
    total t g u (P.erase D) R + ∑ c ∈ U, gain t g (P.erase D) R c := by
  have su : U ⊆ centers u (P.erase D) := hs.trans (Finset.filter_subset _ _)
  have eu : U = (centers u (P.erase D)).filter (· ∈ U) := by
    ext c
    rw [Finset.mem_filter,and_iff_right_of_imp (@su c)]
  unfold total
  conv_rhs => rhs; arg 1; rw [eu]
  rw [Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases p : c ∈ U
  · have m := (Finset.mem_filter.mp (hs p)).2
    have e : kept (Function.update R D U) c = insert D (kept R c) := by
      ext E
      by_cases l : E = D <;> simp [l,p,m,kept,Function.update_of_ne]
    have z : D ∉ kept R c := by simp [kept,h.fresh _ d]
    rw [ite_eq_left p,gain,val,e,Finset.card_insert_of_notMem z]
    ring
  · have e : kept (Function.update R D U) c = kept R c := by
      ext E
      by_cases l : E = D <;> simp [l,p,kept,Function.update_of_ne,h.fresh _ d]
    simp [val,e,p]

/-- Charge all the stars, resolving one class at a time. -/
theorem classes (hw : ∀ i, 0 ≤ w i)
    (hg : ∀ c j, 0 ≤ g c j) (mg : ∀ c, Monotone (g c))
    (bound : ∀ (R : Table ι) c, g c (kept R c).card ≤ cost V (board ι) w (star R c))
    (h : Ready P R) :
    base t * total t g u P R ≤ cost V (board ι) w (pool u P R) := by
  induction P using Finset.strongInductionOn generalizing R with
  | _ P ih =>
  rcases P.eq_empty_or_nonempty with rfl|ne
  · simp [total,show centers u (∅ : Classes ι) = ∅ by ext; simp]
    apply cost_nonneg
  obtain ⟨D,d,p⟩ := Finset.exists_min_image P Finset.card ne
  let P' := P.erase D
  let S := (centers u P').filter fun c => D ∈ masks c
  have pos (c) (_ : c ∈ S) : 0 ≤ gain t g P' R c :=
    sub_nonneg.mpr (avg_mono (rate1 t) (rate0 t) (mg c) _ (Nat.le_succ _))
  obtain ⟨U,su,free,price⟩ := chooseLeaves (a := u) (D := D) pos
    (fun _ e => (Finset.mem_filter.mp e).2)
    (fun _ e => (center_mem.mp (Finset.mem_filter.mp e).1).1)
  have off := ih P' (Finset.erase_ssubset d) (R := R)
    ⟨h.free,fun E e => h.fresh E (Finset.mem_of_mem_erase e)⟩
  have on : Ready P' (Function.update R D U) := by
    constructor
    · intro E
      by_cases e : E = D
      · subst E; rwa [Function.update_self]
      · rw [Function.update_of_ne e]; exact h.free _
    · intro E e
      rw [Function.update_of_ne (Finset.mem_erase.mp e).1]
      exact h.fresh E (Finset.mem_of_mem_erase e)
  have use := ih P' (Finset.erase_ssubset d) on
  rw [update t g h d su] at use
  have top := upper_cost (a := u) hw h p d _ (fun i => hg i _) (bound R)
  have m := move (a := u) (U := U) t hw h p d
  refine le_trans ?_ ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left top (base0 t))
    (mul_le_mul_of_nonneg_left use t.p_pos.le)) (mul_le_mul_of_nonneg_left off t.other.le)).trans m)
  rw [resolve t g p d u,rate]
  have gain' := mul_le_mul_of_nonneg_left price (mul_nonneg (base0 t) t.p_pos.le)
  unfold S P' at *
  linarith only [gain']

/-- Pass from equal-charge stars to the whole board. -/
theorem sum_bound (hw : ∀ i, 0 ≤ w i)
    (hg : ∀ c j, 0 ≤ g c j) (mg : ∀ c, Monotone (g c))
    (bound : ∀ (R : Table ι) c, g c (kept R c).card ≤ cost V (board ι) w (star R c)) :
    capacity C3 / 3 * (base t * ∑ c, avg (1-rate t) (rate t) (g c) (level c).card 0) ≤
      cost V (board ι) w (Finset.univ.filter Valid) := by
  let r : Table ι := fun _ => ∅
  let f (c : Word ι) := avg (1-rate t) (rate t) (g c) (level c).card 0
  let v (a) := base t * ∑ c ∈ centers a Finset.univ, f c
  have eq : ∑ a, v a = base t * ∑ c, f c := by
    simp only [v,centers,Finset.mem_univ,and_true,← Finset.mul_sum,Finset.sum_fiberwise]
  rw [← eq]
  refine (average V v (fun a => mul_nonneg (base0 t) (Finset.sum_nonneg fun c _ =>
    avg_nonneg (rate1 t) (rate0 t) (hg c) _ _))).trans ?_
  refine quotient V _ _ _ _ (fun a => pool a Finset.univ r) v hw ?_ ?_ ?_
  · exact fun _ _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid h⟩
  · intro a b c x y z hx hy hz e
    rw [← (pool_mem.mp hx).1.1,← (pool_mem.mp hy).1.1,← (pool_mem.mp hz).1.1]
    exact residue_line (center_line e)
  · intro a
    have hr : Ready (.univ : Finset (Finset ι)) r :=
      ⟨fun _ => by simp [r,Free],fun _ _ => rfl⟩
    simpa [total,val,pending,count,kept,r,v,f] using classes t g (u := a) hw hg mg bound hr

end Shannon.Layer.Crown
