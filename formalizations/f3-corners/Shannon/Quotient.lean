module

public import Shannon.Program

@[expose] public section

/-!
# Charging for the stages of a program

On words of a fixed type the three cyclic rotations equalize the
products of the list weights. A common hash at each step separates
all three lists at the price of just two hash values. Equal squared
norms then turn pairwise agreement into agreement of the full transcript.
-/

namespace Shannon.TernaryCorner
open Finset
noncomputable section

variable {κ D ι : Type} [Fintype κ] [Fintype D] [Fintype ι]

omit [Fintype D] [Fintype ι] in
/-- The three shared labels of a weak corner force agreement of all
three words once the integer labels have fixed norm on every axis. -/
theorem force_equal (v : D → ℤ) (hv : Function.Injective v)
    (x : ι → Fin 3 → κ → D)
    (hz : ∀ a k, v (x a 0 k) + v (x a 1 k) + v (x a 2 k) = 0)
    (hn : ∀ j a b, ∑ k, v (x a j k)^2 = ∑ k, v (x b j k)^2)
    {a b c : ι} (hab : x a 0 = x b 0) (hac : x a 1 = x c 1) (hbc : x b 2 = x c 2) :
    x a = x b ∧ x a = x c := by
  let u i k := v (x i 0 k)
  let w i k := v (x i 1 k)
  have eq (i k) : u i k + w i k = -v (x i 2 k) := by
    unfold u w
    have := hz i k
    omega
  have hs (i l) : ∑ k, (u i k + w i k)^2 = ∑ k, (u l k + w l k)^2 := by
    simp only [eq, neg_sq, hn 2 i l]
  obtain ⟨r,s⟩ := rigid u w (hn 0) (hn 1) hs (a := a) (b := b) (c := c)
    (by unfold u; rw [hab]) (by unfold w; rw [hac]) (fun k => by rw [eq, eq, hbc])
  have same (i l) (e₀ : x i 0 = x l 0) (e₁ : x i 1 = x l 1) : x i = x l := by
    funext j
    fin_cases j
    · exact e₀
    · exact e₁
    · funext k
      apply hv
      change v (x i 2 k) = v (x l 2 k)
      have g := hz i k
      rw [e₀,e₁] at g
      have := hz l k
      omega
  exact ⟨same _ _ hab (funext fun k => hv (congrFun s k)),
    same _ _ (funext fun k => hv (congrFun r k)) hac⟩

private theorem rotate_sum {A : Type} [AddCommMonoid A] (a : Fin 3) (u : Fin 3 → A)
    (h : u 0 + u 1 + u 2 = 0) : u (a+0) + u (a+1) + u (a+2) = 0 := by
  rw [← Fin.sum_univ_three (fun j => u (a+j))]
  exact (Equiv.sum_comp (Equiv.addLeft a) u).trans ((Fin.sum_univ_three _).trans h)

private theorem to_code [Nonempty κ] [NeZero b] (x : ι → Fin 3 → κ → Fin b → Trit)
    (hz : ∀ a k l, x a 0 k l + x a 1 k l + x a 2 k l = 0)
    (indep : ∀ a b c, x a 0 = x b 0 → x a 1 = x c 1 → x b 2 = x c 2 → a = b ∧ b = c) :
    (Fintype.card ι : ℝ) ≤ (capacity corner ^ b) ^ Fintype.card κ := by
  let e := Fintype.equivFin (κ × Fin b)
  let w (a : ι) (k : Fin (Fintype.card (κ × Fin b))) : Cell :=
    (x a 0 (e.symm k).1 (e.symm k).2, x a 1 (e.symm k).1 (e.symm k).2)
  have code : IsCode corner w := by
    intro a b c h
    have eq (k l) : x a 0 k l = x b 0 k l ∧ x a 1 k l = x c 1 k l ∧
        x b 0 k l + x b 1 k l = x c 0 k l + x c 1 k l := by
      simpa only [corner, w, Equiv.symm_apply_apply] using h (e (k,l))
    apply indep
    · exact funext fun k => funext fun l => (eq k l).1
    · exact funext fun k => funext fun l => (eq k l).2.1
    · funext k l
      have u := hz b k l
      rw [(eq k l).2.2] at u
      exact add_left_cancel (u.trans (hz c k l).symm)
  simpa only [Fintype.card_prod, Fintype.card_fin, ← pow_mul, Nat.mul_comm b] using
    code.card_le_capacity_pow corner_diag (Fintype.card_pos (α := κ × Fin b))

private def loss (r : ℕ) : ℝ := 2 * (12 + 4 * (r : ℝ))^2

/-- Select a subfamily in which offered alternatives of cost at least R
cannot collide. -/
private theorem prune [Nonempty ι] {r : ℕ}
    (x : ι → J → κ → ℤ)
    (hr : ∀ i j k, -(r : ℤ) ≤ x i j k ∧ x i j k ≤ r)
    (hz : ∀ i k, x i 0 k + x i 1 k + x i 2 k = 0)
    (p : ι → J → Plan (κ → ℤ)) {R : ℝ} (hR : 0 < R)
    (hw : ∀ i j, (p i j).offers (x i j) R) :
    ∃ S : Finset ι,
      (Fintype.card ι : ℝ) * R^2 ≤ loss r * (#S : ℝ) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ j, (p a j).offers (x b j) R → x a j = x b j := by
  classical
  let D := {z : ℤ // -(r : ℤ) ≤ z ∧ z ≤ r}
  let clip (u : κ → ℤ) (k : κ) : D :=
    if h : -(r : ℤ) ≤ u k ∧ u k ≤ r then ⟨u k,h⟩ else ⟨0,by omega⟩
  have val (i j k) : (clip (x i j) k).val = x i j k := by simp [clip,hr i j k]
  let L (i : ι) (j : J) := (univ.filter fun a => R ≤ (p i j).cost a).image
    (fun a => clip ((p i j).label a))
  have found (i j y) (h : (p i j).offers y R) : clip y ∈ L i j := by
    obtain ⟨a,e,l⟩ := h
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,l⟩,congrArg clip e⟩
  let M := ⌊1/R⌋₊
  have size (i j) : #(L i j) ≤ M := by
    apply card_image_le.trans
    apply Nat.le_floor
    rw [le_div_iff₀ hR]
    let A := univ.filter fun a => R ≤ (p i j).cost a
    calc
      _ = ∑ _ ∈ A, R := by simp [A]
      _ ≤ ∑ a ∈ A, (p i j).cost a := sum_le_sum fun _ ha => (mem_filter.mp ha).2
      _ ≤ ∑ a, (p i j).cost a := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => Plan.nn _ _)
      _ ≤ 1 := Plan.total _
  have pos : 0 < M := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (card_pos.mpr ⟨_,found _ _ _ (hw i 0)⟩) (size i 0)
  have left : (M : ℝ) * R ≤ 1 := (le_div_iff₀ hR).mp (Nat.floor_le (by positivity))
  obtain ⟨S,count,sep⟩ := separate (fun z : D => z.val) Subtype.val_injective
    (fun z => z.property) (fun i j => clip (x i j)) (by simpa only [val] using hz)
    (fun i j => (L i j).erase (clip (x i j)))
    pos (fun i j => card_erase_le.trans (size i j)) (fun _ _ _ h => (mem_erase.mp h).1.symm)
  refine ⟨S, ?_, ?_⟩
  · have count' : (Fintype.card ι : ℝ) ≤ 2 * ((12 + 4 * (r : ℝ))*M)^2 * #S := by
      exact_mod_cast count
    calc
      _ ≤ 2 * ((12 + 4 * (r : ℝ))*M)^2 * #S * R^2 := by gcongr
      _ = loss r * ((M : ℝ)*R)^2 * #S := by unfold loss; ring
      _ ≤ loss r * (1:ℝ)^2 * #S := by unfold loss; gcongr
      _ = _ := by ring
  · intro a ha b hb j e
    have eq : clip (x a j) = clip (x b j) := by
      by_contra h
      exact sep a ha b hb j (mem_erase.mpr ⟨Ne.symm h,found _ _ _ e⟩)
    exact funext fun k => (val _ _ _).symm.trans
      ((congrArg Subtype.val (congrFun eq k)).trans (val _ _ _))

omit [Fintype ι] in
/-- A constant loss at each of finitely many steps. -/
private theorem repeat_prune {I : Type} (a : I → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (keep : I → ι → ι → Prop)
    (step : ∀ t (S : Finset ι), ∃ T ⊆ S, (#S : ℝ) * (a t)^2 ≤ B * #T ∧
      ∀ i ∈ T, ∀ j ∈ T, keep t i j)
    (K : Finset I) (S : Finset ι) :
    ∃ T ⊆ S, (#S : ℝ) * (∏ t ∈ K, a t)^2 ≤ B^#K * #T ∧
      ∀ t ∈ K, ∀ i ∈ T, ∀ j ∈ T, keep t i j := by
  classical
  induction K using Finset.induction_on generalizing S with
  | empty => exact ⟨S,Subset.rfl,by simp⟩
  | insert t K ht ih =>
    obtain ⟨U,hu,c,d⟩ := step t S
    obtain ⟨T,hT,f,g⟩ := ih U
    refine ⟨T,hT.trans hu,?_,?_⟩
    · rw [prod_insert ht,card_insert_of_notMem ht, mul_pow, ← mul_assoc, pow_succ' B]
      calc
        _ ≤ B * #U * (∏ i ∈ K, a i)^2 := mul_le_mul_of_nonneg_right c (sq_nonneg _)
        _ = B * ((#U : ℝ) * (∏ i ∈ K, a i)^2) := mul_assoc _ _ _
        _ ≤ B * (B^#K * #T) := mul_le_mul_of_nonneg_left f hb
        _ = _ := (mul_assoc _ _ _).symm
    · intro k hk i hi j hj
      rcases mem_insert.mp hk with rfl|e
      · exact d i (hT hi) j (hT hj)
      · exact g _ e _ hi _ hj

/-- One occurrence of the corner relation on a block with b trits. -/
def physical (b : ℕ) : Game where
  X := {x : J → Fin b → Trit // ∀ i, x 0 i + x 1 i + x 2 i = 0}
  same a b j := a.val j = b.val j
  weight _ := 1
  nn _ := zero_le_one

namespace Program
variable {b l : ℕ} (p : Program l (physical b))

private theorem balanced [NeZero b] [Nonempty κ] {r : ℕ}
    (hr : ∀ t e j, -(r : ℤ) ≤ p.lab t e j ∧ p.lab t e j ≤ r)
    (x : ι → κ → p.E) (inj : Function.Injective x) (rot : κ → J)
    (norm : ∀ (u : J → p.E → ℤ) i h,
      ∑ k, u (rot k) (x i k) = ∑ k, u (rot k) (x h k))
    (U : Fin l → ℝ) (hu : ∀ t, 0 ≤ U t)
    (wt : ∀ t i j, ∏ k, p.cost t (x i k) (rot k+j) = U t) :
    (Fintype.card ι : ℝ) * (∏ t, U t)^2 ≤
      (loss r)^l * (capacity corner^b)^Fintype.card κ := by
  classical
  let a (t : Fin l) (i : ι) (j : J) (k : κ) := p.lab t (x i k) (rot k+j)
  let z (i : ι) (j : J) (k : κ) := (p.input (x i k)).val (rot k+j)
  have ha (t i k) : a t i 0 k + a t i 1 k + a t i 2 k = 0 :=
    rotate_sum (rot k) (p.lab t (x i k)) (p.zero _ _)
  have hz (i k m) : z i 0 k m + z i 1 k m + z i 2 k m = 0 :=
    rotate_sum (rot k) (fun j => (p.input (x i k)).val j m) ((p.input _).property _)
  have recover (t i h) (e : a t i = a t h) (k) : p.lab t (x i k) = p.lab t (x h k) := by
    funext j
    simpa only [a,add_sub_cancel] using congrFun (congrFun e (j-rot k)) k
  let keep (t : Fin l) (i h : ι) := ∀ j, z i j = z h j →
    (∀ m < t, a m i = a m h) → a t i j = a t h j
  have pl : 0 ≤ loss r := by unfold loss; positivity
  have step (t : Fin l) (S : Finset ι) :
      ∃ T ⊆ S, (#S : ℝ) * (U t)^2 ≤ loss r * #T ∧ ∀ i ∈ T, ∀ h ∈ T, keep t i h := by
    by_cases hp : S.Nonempty ∧ 0 < U t
    · let : Nonempty S := hp.1.to_subtype
      choose c hc using fun (i : S) j k => p.cover t (x i.val k) (rot k+j)
      have offer (i h : S) (j : J) (e : z i j = z h j) (w : ∀ m < t, a m i = a m h) :
          (Plan.parallel (c i j)).offers (a t h j) (U t) := by
        rw [← wt t h j]
        exact Plan.offers_parallel (fun _ => p.nn _ _ _) (fun k =>
          hc i j k _ (congrFun e k) (fun m hm => recover m _ _ (w m hm) k))
      obtain ⟨T,cnt,sep⟩ := prune (fun (i : S) => a t i.val) (r := r)
        (fun _ _ _ => hr _ _ _) (fun i => ha _ i) (fun i j => Plan.parallel (c i j)) hp.2
        (fun i j => offer i i j rfl (fun _ _ => rfl))
      refine ⟨T.map (Function.Embedding.subtype (· ∈ S)), ?_, ?_, ?_⟩
      · intro i hi
        obtain ⟨j,_,rfl⟩ := mem_map.mp hi
        exact j.property
      · simpa only [card_map,Fintype.card_coe] using cnt
      · intro i hi h hh
        obtain ⟨i,ui,rfl⟩ := mem_map.mp hi
        obtain ⟨h,uh,rfl⟩ := mem_map.mp hh
        exact fun j e w => sep _ ui _ uh j (offer i h j e w)
    · refine ⟨∅,empty_subset _,?_,by simp⟩
      by_cases e : S.Nonempty
      · have := le_antisymm (not_lt.mp (fun h => hp ⟨e,h⟩)) (hu t)
        simp [this]
      · simp [not_nonempty_iff_eq_empty.mp e]
  obtain ⟨T,_,cnt,sep⟩ := repeat_prune U pl keep step univ univ
  have code : (#T : ℝ) ≤ (capacity corner^b)^Fintype.card κ := by
    rw [← Fintype.card_coe]
    apply to_code (fun i : T => z i.val) (fun i => hz i.val)
    intro i h m e₀ e₁ e₂
    have agree (t) : a t i = a t h ∧ a t i = a t m := by
      induction t using WellFoundedLT.induction with
      | ind t ih =>
        have z₀ := sep t (mem_univ _) _ i.property _ h.property 0 e₀ (fun s l => (ih s l).1)
        have z₁ := sep t (mem_univ _) _ i.property _ m.property 1 e₁ (fun s l => (ih s l).2)
        have z₂ := sep t (mem_univ _) _ h.property _ m.property 2 e₂
          (fun s l => (ih s l).1.symm.trans (ih s l).2)
        exact force_equal id Function.injective_id (a t) (ha t)
          (fun j => norm fun r e => p.lab t e (r+j) ^ 2) z₀ z₁ z₂
    have same (u v : T) (e : ∀ t, a t u = a t v) : u = v :=
      Subtype.ext (inj (funext fun k => p.determine _ _ (fun t => recover t _ _ (e t) k)))
    exact ⟨same i h (fun t => (agree t).1),
      same h m (fun t => (agree t).1.symm.trans (agree t).2)⟩
  rw [card_univ,card_univ,Fintype.card_fin] at cnt
  exact cnt.trans (mul_le_mul_of_nonneg_left code (pow_nonneg pl _))

variable [NeZero b] [DecidableEq p.E]

private theorem one_profile {n r : ℕ} (hn : 0 < n)
    (hr : ∀ t e j, -(r : ℤ) ≤ p.lab t e j ∧ p.lab t e j ≤ r)
    (t : p.E → Fin (n+1)) :
    ∑ a : {a : Fin n → p.E // profile a = t}, ∏ i, p.reward (a.val i) ≤
      (loss r)^l * (capacity corner^b)^n := by
  classical
  let T := {a : Fin n → p.E // profile a = t}
  have hc : 0 < capacity corner := zero_lt_one.trans_le (one_le_capacity corner_diag)
  have pl : 1 ≤ (loss r)^l := one_le_pow₀ (by unfold loss; nlinarith [Nat.cast_nonneg (α := ℝ) r])
  cases isEmpty_or_nonempty T with
  | inl empty =>
    have : IsEmpty {a : Fin n → p.E // profile a = t} := empty
    rw [Fintype.sum_empty]
    exact mul_nonneg (zero_le_one.trans pl) (by positivity)
  | inr occ =>
    let z := Classical.choice occ
    let U (m : Fin l) := ∏ i, ∏ j, p.cost m (z.val i) j
    have price : (∏ i, p.reward (z.val i))^3 = (∏ m, U m)^2 := by
      rw [← prod_pow]
      simp only [reward,physical,one_mul,rate_cube,prod_pow]
      unfold U
      conv_rhs => rw [prod_comm]
    let x (a : J → T) (k : J × Fin n) := (a k.1).val k.2
    have inj : Function.Injective x := by
      intro a b eq
      exact funext fun j => Subtype.ext (funext fun i => congrFun eq (j,i))
    have norm (u : J → p.E → ℤ) (a c : J → T) :
        ∑ k, u k.1 (x a k) = ∑ k, u k.1 (x c k) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact sum_congr rfl fun j _ => profile_sum (u j)
        ((a j).property.trans (c j).property.symm)
    have wt (m a j) : ∏ k, p.cost m (x a k) (k.1+j) = U m := by
      rw [Fintype.prod_prod_type]
      calc
        _ = ∏ r : J, ∏ i, p.cost m (z.val i) (r+j) :=
          prod_congr rfl fun r _ => profile_prod (fun e => p.cost m e (r+j))
            ((a r).property.trans z.property.symm)
        _ = _ := by
          rw [prod_comm]
          exact prod_congr rfl fun i _ => Equiv.prod_comp (Equiv.addRight j) (p.cost m (z.val i))
    let : NeZero n := ⟨hn.ne'⟩
    have h := p.balanced hr x inj Prod.fst norm U
      (fun _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ => p.nn _ _ _) wt
    rw [Fintype.card_fun,Fintype.card_prod, show Fintype.card J = 3 from Fintype.card_fin _,
      Fintype.card_fin, Nat.cast_pow, Nat.mul_comm 3 n, pow_mul, ← price, ← mul_pow] at h
    have matching (a : T) : ∏ i, p.reward (a.val i) = ∏ i, p.reward (z.val i) :=
      profile_prod p.reward (a.property.trans z.property.symm)
    rw [sum_eq_card_nsmul (fun a _ => matching a), card_univ, nsmul_eq_mul]
    apply le_of_pow_le_pow_left₀ (show (3 : ℕ) ≠ 0 by decide) (mul_nonneg (zero_le_one.trans pl)
      (by positivity))
    rw [mul_pow ((loss r)^l)]
    exact h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ pl (by decide)) (by positivity))

omit [DecidableEq p.E] in
theorem bound : ∑ e, p.reward e ≤ capacity corner^b := by
  classical
  let r := univ.sup fun u : Fin l × p.E × J => (p.lab u.1 u.2.1 u.2.2).natAbs
  have hr (t e j) : -(r : ℤ) ≤ p.lab t e j ∧ p.lab t e j ≤ r := by
    have z : (p.lab t e j).natAbs ≤ r := le_sup
      (f := fun u : Fin l × p.E × J => (p.lab u.1 u.2.1 u.2.2).natAbs) (mem_univ (t,e,j))
    omega
  have hc : 0 < capacity corner := zero_lt_one.trans_le (one_le_capacity corner_diag)
  apply absorb (K := (loss r)^l) (Fintype.card p.E) (by positivity) (by unfold loss; positivity)
  intro n hn
  let V := (loss r)^l * (capacity corner^b)^n
  calc
    _ = ∏ _ : Fin n, ∑ e, p.reward e := by simp
    _ = ∑ a : Fin n → p.E, ∏ i, p.reward (a i) := Fintype.prod_sum (fun _ e => p.reward e)
    _ = ∑ t : p.E → Fin (n+1), ∑ a : {a : Fin n → p.E // profile a = t},
          ∏ i, p.reward (a.val i) :=
      (Fintype.sum_fiberwise profile (fun a : Fin n → p.E => ∏ i, p.reward (a i))).symm
    _ ≤ ∑ _ : p.E → Fin (n+1), V := sum_le_sum fun t _ => p.one_profile hn hr t
    _ = _ := by simp [V]

end Program

/-- Bound a program on b trits by the b-th power of the corner capacity. -/
theorem Earns.bound {n b : ℕ} [NeZero b] {r : ℝ} (h : Earns n (physical b) r) :
    r ≤ capacity corner^b := by
  obtain ⟨p,hp⟩ := h
  exact hp.trans p.bound

end
end Shannon.TernaryCorner
