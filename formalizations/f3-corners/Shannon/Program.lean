module

public import Shannon.TernaryCorners

@[expose] public section

/-!
# Successive integer labels

An entry gives each of three observers some information. At each step they
write integers with sum zero, then learn all three integers. An observer
has a budget of one for the possible next integers given its information.
The final transcript must identify the entry. The product of the amounts
spent, to the power 2/3, is the factor in its contribution.

This file gives the composition rules. The coding argument justifying the
exponent for corners is in Quotient.
-/

namespace Shannon.TernaryCorner
open Finset
noncomputable section

abbrev J := Fin 3

/-- The factor charged for a product of three list weights. -/
def rate (a : ℝ) := (a^2) ^ (3⁻¹ : ℝ)

theorem rate_nonneg (a : ℝ) : 0 ≤ rate a := Real.rpow_nonneg (sq_nonneg _) _

@[simp] theorem rate_cube (a : ℝ) : rate a ^ 3 = a^2 := by
  simpa [rate] using Real.rpow_inv_natCast_pow (sq_nonneg a) (by decide : (3 : ℕ) ≠ 0)

@[simp] theorem rate_one : rate 1 = 1 := by simp [rate]

theorem rate_mul (a b : ℝ) : rate (a*b) = rate a * rate b := by
  rw [rate, mul_pow, Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
  rfl

theorem rate_prod {I : Type} [Fintype I] (a : I → ℝ) :
    rate (∏ i, a i) = ∏ i, rate (a i) := by
  classical
  let f : ℝ →* ℝ := ⟨⟨rate, rate_one⟩, rate_mul⟩
  exact map_prod f a univ

/-- A finite list of alternatives. Repetitions are allowed. -/
structure Plan (D : Type) where
  I : Type
  [fin : Fintype I]
  label : I → D
  cost : I → ℝ
  nn : ∀ i, 0 ≤ cost i
  total : ∑ i, cost i ≤ 1

attribute [instance] Plan.fin

variable {D T : Type}

def Plan.offers (p : Plan D) (d : D) (r : ℝ) :=
  ∃ i, p.label i = d ∧ r ≤ p.cost i

def Plan.map (p : Plan D) (f : D → T) : Plan T where
  I := p.I
  label i := f (p.label i)
  cost := p.cost
  nn := p.nn
  total := p.total

theorem Plan.offers.map {p : Plan D} {d : D} {r : ℝ} (h : p.offers d r) (f : D → T) :
    (p.map f).offers (f d) r := by
  obtain ⟨i,e,l⟩ := h
  exact ⟨i,congrArg f e,l⟩

variable {I : Type} [Fintype I]

open scoped Classical in
def Plan.parallel (p : I → Plan D) : Plan (I → D) where
  I := ∀ i, (p i).I
  label a i := (p i).label (a i)
  cost a := ∏ i, (p i).cost (a i)
  nn a := prod_nonneg fun _ _ => Plan.nn _ _
  total := by
    rw [← Fintype.prod_sum (fun i => (p i).cost)]
    exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => Plan.nn _ _) fun _ _ => Plan.total _

theorem Plan.offers_parallel {p : I → Plan D} {d : I → D} {r : I → ℝ}
    (nn : ∀ i, 0 ≤ r i) (h : ∀ i, (p i).offers (d i) (r i)) :
    (Plan.parallel p).offers d (∏ i, r i) := by
  choose a e l using h
  exact ⟨a, funext e, prod_le_prod₀ (fun i _ => nn i) fun i _ => l i⟩

/-- Parallel labels can be packed by an integer linear form injective
on the finite set of labels that occur. -/
theorem pack_linear {E : Type} [Fintype E] (x : E → I → ℤ) :
    ∃ f : (I → ℤ) →+ ℤ, ∀ i j, f (x i) = f (x j) → x i = x j := by
  classical
  suffices ∀ s : Finset I, ∃ f : (I → ℤ) →+ ℤ, ∀ i j, f (x i) = f (x j) →
      ∀ k ∈ s, x i k = x j k by
    obtain ⟨f,h⟩ := this univ
    exact ⟨f,fun i j e => funext fun k => h i j e k (mem_univ k)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨f,h⟩ := ih
    let B := univ.sup fun e : E => (x e i).natAbs
    let m : ℤ := 2 * (B : ℤ) + 1
    let g : (I → ℤ) →+ ℤ :=
      ⟨⟨fun v => v i + m * f v, by simp⟩, by intros; simp [mul_add]; ring⟩
    refine ⟨g, fun a b eq k hk => ?_⟩
    have ha : (x a i).natAbs ≤ B := le_sup (f := fun e => (x e i).natAbs) (mem_univ _)
    have hb : (x b i).natAbs ≤ B := le_sup (f := fun e => (x e i).natAbs) (mem_univ _)
    change x a i + m * f (x a) = x b i + m * f (x b) at eq
    have l : m ∣ x a i - x b i := ⟨f (x b) - f (x a),by rw [mul_sub]; linarith⟩
    have p := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs l (by unfold m; omega))
    rcases mem_insert.mp hk with rfl|hk
    · exact p
    · rw [p] at eq
      exact h a b (mul_left_cancel₀ (by unfold m; omega : m ≠ 0) (add_left_cancel eq)) k hk

/-- The relation `same` says when observer j has the same input
in two entries. `weight` accounts for earlier steps. -/
structure Game where
  X : Type
  same : X → X → J → Prop
  weight : X → ℝ
  nn : ∀ x, 0 ≤ weight x

variable {G H : Game} {n : ℕ}

/-- A successful list of n steps. The observers can use the full
transcript of all strictly earlier steps. -/
structure Program (n : ℕ) (G : Game) where
  E : Type
  [fin : Fintype E]
  input : E → G.X
  lab : Fin n → E → J → ℤ
  zero : ∀ t e, lab t e 0 + lab t e 1 + lab t e 2 = 0
  determine : ∀ e d, (∀ t, lab t e = lab t d) → e = d
  cost : Fin n → E → J → ℝ
  nn : ∀ t e j, 0 ≤ cost t e j
  cover : ∀ t e j, ∃ p : Plan ℤ, ∀ d, G.same (input e) (input d) j →
    (∀ k < t, lab k e = lab k d) → p.offers (lab t d j) (cost t d j)

attribute [instance] Program.fin

def Program.reward (p : Program n G) (e : p.E) :=
  G.weight (p.input e) * rate (∏ t, ∏ j, p.cost t e j)

theorem Program.reward_nn (p : Program n G) (e : p.E) : 0 ≤ p.reward e :=
  mul_nonneg (G.nn _) (rate_nonneg _)

def Earns (n : ℕ) (G : Game) (r : ℝ) := ∃ p : Program n G, r ≤ ∑ e, p.reward e

namespace Earns

variable {r s : ℝ}

theorem mono (h : Earns n G r) (l : s ≤ r) : Earns n G s := by
  obtain ⟨p,m⟩ := h
  exact ⟨p,l.trans m⟩

theorem nonneg (h : Earns n G r) : Earns n G (max r 0) := by
  obtain ⟨p,m⟩ := h
  exact ⟨p,max_le m (sum_nonneg fun _ _ => p.reward_nn _)⟩

/-- Giving the observers at least as much information preserves a bound. -/
theorem map (h : Earns n G r) (f : G.X → H.X)
    (hs : ∀ x y j, H.same (f x) (f y) j → G.same x y j)
    (hw : ∀ x, G.weight x ≤ H.weight (f x)) : Earns n H r := by
  obtain ⟨p,m⟩ := h
  let q : Program n H := {
    E := p.E
    input := f ∘ p.input
    lab := p.lab
    zero := p.zero
    determine := p.determine
    cost := p.cost
    nn := p.nn
    cover := fun t e j => by
      obtain ⟨c,hc⟩ := p.cover t e j
      exact ⟨c,fun d u => hc d (hs _ _ _ u)⟩ }
  refine ⟨q,m.trans (sum_le_sum fun e _ => ?_)⟩
  exact mul_le_mul_of_nonneg_right (hw _) (rate_nonneg _)

end Earns

abbrev together (g : I → Game) : Game where
  X := ∀ i, (g i).X
  same a b j := ∀ i, (g i).same (a i) (b i) j
  weight x := ∏ i, (g i).weight (x i)
  nn _ := prod_nonneg fun i _ => (g i).nn _

/-- Independent programs of the same depth can run in parallel. -/
theorem Earns.parallel {g : I → Game} {r : I → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hp : ∀ i, Earns n (g i) (r i)) :
    Earns n (together g) (∏ i, r i) := by
  classical
  choose p h using hp
  let E := ∀ i, (p i).E
  let a (t : Fin n) (e : E) (j : J) (i : I) := (p i).lab t (e i) j
  obtain ⟨f,inj⟩ := pack_linear (fun u : Fin n × E × J => a u.1 u.2.1 u.2.2)
  have recover (t : Fin n) (e d : E) (eq : (fun j => f (a t e j)) = fun j => f (a t d j)) (i) :
      (p i).lab t (e i) = (p i).lab t (d i) := by
    exact funext fun j => congrFun (inj (t,e,j) (t,d,j) (congrFun eq j)) i
  let q : Program n (together g) := {
    E := E
    input := fun e i => (p i).input (e i)
    lab := fun t e j => f (a t e j)
    zero := fun t e => by
      rw [← map_add, ← map_add, show a t e 0 + a t e 1 + a t e 2 = 0 from
        funext fun i => (p i).zero t (e i), map_zero]
    determine := fun e d u => funext fun i => (p i).determine (e i) (d i)
      fun t => recover t e d (u t) i
    cost := fun t e j => ∏ i, (p i).cost t (e i) j
    nn := fun _ _ _ => prod_nonneg fun _ _ => Program.nn _ _ _ _
    cover := fun t e j => by
      choose c hc using fun i => (p i).cover t (e i) j
      refine ⟨(Plan.parallel c).map f,fun d u v => Plan.offers.map ?_ f⟩
      exact Plan.offers_parallel (r := fun i => (p i).cost t (d i) j)
        (fun _ => Program.nn _ _ _ _) (fun i => hc i (d i) (u i)
          (fun k hk => recover k e d (v k hk) i)) }
  refine ⟨q, (prod_le_prod₀ (fun i _ => hr i) (fun i _ => h i)).trans ?_⟩
  rw [Fintype.prod_sum (fun i => (p i).reward)]
  apply le_of_eq
  apply sum_congr rfl
  intro e _
  change ∏ i, (g i).weight ((p i).input (e i)) * rate (∏ t, ∏ j, (p i).cost t (e i) j) =
    (∏ i, (g i).weight ((p i).input (e i))) * rate (∏ t, ∏ j, ∏ i, (p i).cost t (e i) j)
  rw [prod_mul_distrib, ← rate_prod]
  congr 2
  rw [prod_comm]
  exact prod_congr rfl fun t _ => prod_comm

/-- Open with a triple of integer labels, then select a program using
that triple. M pays for a common normalization of the first lists. -/
theorem Earns.start {g : I → Game} {r : I → ℝ}
    (hp : ∀ i, Earns n (g i) (r i))
    (a : I → J → ℤ) (hz : ∀ i, a i 0 + a i 1 + a i 2 = 0) (ha : Function.Injective a)
    (x : (i : I) → (g i).X → G.X)
    (hs : ∀ i y z j, G.same (x i y) (x i z) j → (g i).same y z j)
    (w : (i : I) → (g i).X → J → ℝ)
    (nn : ∀ i y j, 0 ≤ w i y j)
    (hc : ∀ v j, ∃ p : Plan ℤ, ∀ i y, G.same v (x i y) j → p.offers (a i j) (w i y j))
    {M : ℝ} (hm : 0 < M)
    (hw : ∀ i y, (g i).weight y ≤ M * (G.weight (x i y) * rate (∏ j, w i y j))) :
    Earns (n+1) G ((∑ i, r i) / M) := by
  classical
  choose p h using hp
  let E := Σ i, (p i).E
  let lab : Fin (n+1) → E → J → ℤ :=
    Fin.cases (fun e => a e.1) (fun t e => (p e.1).lab t e.2)
  let cost : Fin (n+1) → E → J → ℝ :=
    Fin.cases (fun e => w e.1 ((p e.1).input e.2)) (fun t e => (p e.1).cost t e.2)
  have fst (e : E) : lab 0 e = a e.1 := rfl
  have tail (t : Fin n) (e : E) : lab t.succ e = (p e.1).lab t e.2 := by simp [lab]
  let q : Program (n+1) G := {
    E := E
    input := fun e => x e.1 ((p e.1).input e.2)
    lab := lab
    cost := cost
    zero := fun t e => by
      cases t using Fin.cases with
      | zero => exact hz _
      | succ t => rw [tail]; exact (p e.1).zero _ _
    nn := fun t e j => by
      cases t using Fin.cases with
      | zero => exact nn _ _ _
      | succ t => simpa [cost] using (p e.1).nn t e.2 j
    determine := fun ⟨i,e⟩ ⟨j,d⟩ eq => by
      obtain rfl := ha (show a i = a j from eq 0)
      exact congrArg (Sigma.mk i) ((p i).determine e d (fun t => by
        simpa only [tail] using eq t.succ))
    cover := fun t ⟨i,e⟩ j => by
      cases t using Fin.cases with
      | zero =>
        obtain ⟨c,l⟩ := hc (x i ((p i).input e)) j
        exact ⟨c,fun d v _ => l d.1 _ v⟩
      | succ t =>
        obtain ⟨c,l⟩ := (p i).cover t e j
        refine ⟨c,?_⟩
        rintro ⟨k,d⟩ he eq
        obtain rfl := ha (show a i = a k from eq 0 (Fin.succ_pos _))
        simp only [tail,cost,Fin.cases_succ]
        exact l d (hs _ _ _ _ he) (fun u hu => by
          simpa only [tail] using eq u.succ (Fin.succ_lt_succ_iff.mpr hu)) }
  refine ⟨q, (div_le_iff₀' hm).mpr ?_⟩
  change ∑ i, r i ≤ M * ∑ e : E, q.reward e
  rw [Fintype.sum_sigma, mul_sum]
  apply sum_le_sum
  intro i _
  apply (h i).trans
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  unfold Program.reward
  change _ ≤ M * (G.weight (x i ((p i).input e)) * rate (∏ t, ∏ j, cost t ⟨i,e⟩ j))
  rw [Fin.prod_univ_succ,rate_mul]
  simp only [cost,Fin.cases_zero,Fin.cases_succ]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hw i ((p i).input e))
    (rate_nonneg (∏ t, ∏ j, (p i).cost t e j))

end
end Shannon.TernaryCorner
