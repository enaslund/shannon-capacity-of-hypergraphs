module

public import Shannon.CrownStar

@[expose] public section

/-!
# A polynomial comparison for the one-tip graph

Each ordinary position contributes a+b. A Z position contributes
either (1-λ)z or λz, with the latter advancing the leaf count.
-/

noncomputable section
namespace Shannon.Layer.Crown
open Tensor Target
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {V : Global cap} (t u v : Axial.Contact V) {a b z d : ℝ} {n : ℕ}

def Q (V : Global cap) (a b z d : ℝ) := tip.price V ![a,b,z,d]

private def mass (a b z : ℝ) (c : Word (Fin n)) := ∏ i, ![a,b,z] (c i)
private def weight (a b z d : ℝ) (x : Point (Fin n)) := ∏ i, ![a,b,z,d] (encode x i)

private lemma mp (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) (c : Word (Fin n)) :
    0 < mass a b z c := by
  apply Finset.prod_pos
  intro i _
  generalize c i = j
  fin_cases j <;> assumption

private lemma center_letter (c : Word (Fin n)) (i : Fin n) :
    ![a,b,z,d] (encode (c,level c) i) = ![a,b,z] (c i) := by
  simp only [encode,atLevel]
  generalize c i = e
  fin_cases e <;> rfl

private lemma leaf_weight (hz : 0 < z) (c : Word (Fin n)) {D : Finset (Fin n)}
    (h : D ∈ masks c) : weight a b z d (c,D) = mass a b z c / z * d := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  have eq (j) (hj : j ∈ Finset.univ.erase i) :
      ![a,b,z,d] (encode (c,(level c).erase i) j) = ![a,b,z] (c j) := by
    rw [← center_letter (d := d)]
    simp [encode,(Finset.mem_erase.mp hj).1]
  have at_i : encode (c,(level c).erase i) i = 3 := (tpos i).mpr ⟨hi,Finset.notMem_erase _ _⟩
  unfold weight mass
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => ![a,b,z] (c j)) (Finset.mem_univ i),
    Finset.prod_congr rfl eq,at_i,atLevel.mp hi]
  simp [mul_div_cancel_right₀ _ hz.ne']

private lemma polynomial (a b z p : ℝ) (f : ℕ → ℝ) (n j : ℕ) :
    ∑ c : Word (Fin n), mass a b z c * avg (1-p) p f (level c).card j =
      avg (a+b+(1-p)*z) (p*z) f n j := by
  induction n generalizing j with
  | zero => simp [level,mass,avg]
  | succ n ih =>
    let F (c : Word (Fin (n+1))) := mass a b z c * avg (1-p) p f (level c).card j
    have parts (i : Fin 3) (c : Word (Fin n)) :
        F (Fin.cons i c) = ![a,b,z] i *
          (mass a b z c * avg (1-p) p f ((level c).card + if i = 2 then 1 else 0) j) := by
      have eq : (level (Fin.cons i c)).card = (level c).card + if i = 2 then 1 else 0 := by
        simp only [level,Finset.card_filter,Fin.sum_univ_succ (n := n),Fin.cons_zero,Fin.cons_succ]
        exact add_comm _ _
      unfold F mass
      rw [Fin.prod_univ_succ (n := n),eq]
      simp [mul_assoc]
    rw [← (Fin.consEquiv (n := n) (fun _ => Fin 3)).sum_comp F,Fintype.sum_prod_type]
    change ∑ i : Fin 3, ∑ c : Word (Fin n), F (Fin.cons i c) = _
    simp_rw [parts]
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,show (0:Fin 3) ≠ 2 by decide,
      show (1:Fin 3) ≠ 2 by decide,ite_false,ite_true,add_zero,avg]
    simp only [mul_add,Finset.sum_add_distrib,← Finset.mul_sum]
    have eq (c : Word (Fin n)) (r : ℝ) (k : ℕ) :
        mass a b z c * (r * avg (1-p) p f (level c).card k) =
        r * (mass a b z c * avg (1-p) p f (level c).card k) := mul_left_comm _ _ _
    simp_rw [eq,← Finset.mul_sum,ih]
    ring!

private def power (n : ℕ) : Model (Fin n → Fin 4) :=
  ⟨fun x y z => ∀ i, tip.H (x i) (y i) (z i),fun _ _ => tip.diag _⟩

private def prod (w : Fin 4 → ℝ) (x : Fin n → Fin 4) := ∏ i, w (x i)

private lemma up (V : Global cap) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (n : ℕ) :
    (power n).price V (prod w) ≤ tip.price V w ^ n := by
  have pos (n : ℕ) : ∃ x : Fin n → Fin 4, 0 < prod w x :=
    ⟨fun _ => 0, Finset.prod_pos fun _ _ => hw _⟩
  induction n with
  | zero => exact ((power 0).upper V (w := prod w) (by simp [prod])).trans (by simp [prod])
  | succ n ih =>
    let A := tip.graph w ⟨0,hw _⟩
    let B := (power n).graph (prod w) (pos n)
    let C := (power (n+1)).graph (prod w) (pos (n+1))
    have h : V.val C ≤ V.val (Signed.product A B) := by
      refine V.transport _ _ ⟨fun x : Fin (n+1) → Fin 4 => (x 0,fun i : Fin n => x i.succ),?_,?_⟩
      · intro x y z e i
        cases i using Fin.cases
        · exact e.1
        · exact e.2 _
      · intro x
        change (w (x 0)).toNNReal * (prod w (fun i : Fin n => x i.succ)).toNNReal =
          (prod w (n := n+1) x).toNNReal
        unfold prod
        rw [Fin.prod_univ_succ (n := n),Real.toNNReal_mul (hw _).le]
    rw [V.multiply A B (Signed.product A B) rfl] at h
    rw [pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (tip.nonneg _ _))
    rw [(power _).eq V (pos _),tip.eq V ⟨0,hw _⟩,(power _).eq V (pos _)]
    exact h

theorem comparison (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) (hd : 0 < d) :
    capacity C3 / 3 * (base t * (avg (a+b+(1-rate t)*z) (rate t*z) (price u v z d) n 0 / z)) ≤
      Q V a b z d ^ n := by
  have pos (i) : 0 < ![a,b,z,d] i := by fin_cases i <;> assumption
  let w := weight (n := n) a b z d
  have hw (i) : 0 ≤ w i := (Finset.prod_pos fun _ _ => pos _).le
  let g (c : Word (Fin n)) (j : ℕ) := mass a b z c / z * price u v z d j
  have hp (c : Word (Fin n)) := div_pos (mp ha hb hz c) hz
  have bound (R : Table (Fin n)) (c) :
      g c (kept R c).card ≤ cost V (board (Fin n)) w (star R c) := by
    refine star_cost u v hz hd (hp c) hw ?_ (fun D h => leaf_weight hz c h) (Finset.filter_subset _ _)
    simp [w,weight,mass,center_letter,div_mul_cancel₀ _ hz.ne']
  have h := sum_bound t g hw (fun c j => (mul_pos (hp c) (price_pos u v hz d j)).le)
    (fun c _ _ e => mul_le_mul_of_nonneg_left (price_mono u v z d e) (hp c).le) bound
  have scale' (c : Word (Fin n)) (m j) :
      avg (1-rate t) (rate t) (g c) m j =
      mass a b z c * avg (1-rate t) (rate t) (price u v z d) m j / z := by
    induction m generalizing j with
    | zero => simp [avg,g]; ring
    | succ m ih => rw [avg,ih,ih,avg]; ring
  simp_rw [scale',← Finset.sum_div,polynomial] at h
  refine h.trans (le_trans ?_ (up V pos n))
  let s := (Finset.univ : Finset (Point (Fin n))).filter Valid
  by_cases e : ∃ i : s, 0 < w i
  · rw [cost,(block _ _).eq V e,(power _).eq V ⟨fun _ => 0,Finset.prod_pos fun _ _ => pos _⟩]
    exact V.transport _ _ ⟨fun i : s => encode i.val,fun _ _ _ h => h,fun _ => rfl⟩
  · rw [cost,Model.price,dite_eq_right e]
    exact (power _).nonneg _ _

end Shannon.Layer.Crown
