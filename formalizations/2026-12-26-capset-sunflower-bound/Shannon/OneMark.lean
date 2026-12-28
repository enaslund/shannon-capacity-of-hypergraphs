module

public import Shannon.ActiveLayer
public import Shannon.AdmEven

@[expose] public section

/-!
# One marked letter in the even class

On words with a single occurrence of the third letter, keep the heavier
parity of the number of second letters. All weak triples then have equal
ranks and are coordinatewise ternary lines. The binary flag estimate
therefore applies separately in every rank.
-/

noncomputable section

namespace Shannon.Adm.OneMark
open Tensor Flags Layer
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def link (i j k : Fin 3) := evenRel i.castSucc j.castSucc k.castSucc

instance (i j k : Fin 3) : Decidable (link i j k) := by unfold link; infer_instance

def system (ι : Type) : Model (Word ι) :=
  ⟨fun x y z => ∀ t, link (x t) (y t) (z t), fun x t => evenModel.diag (x t).castSucc⟩

private def bit (i : Fin 3) : ℕ := if i = 1 then 1 else 0
private def mark (i : Fin 3) : ℕ := if i = 2 then 1 else 0

variable {x y z : Word ι}

omit [DecidableEq ι] [Fintype ι] in
private lemma rot (e : (system ι).H x y z) : (system ι).H y z x :=
  fun i => (show ∀ a b c, link a b c → link b c a by decide) _ _ _ (e i)

omit [DecidableEq ι] in
private lemma bits (x : Word ι) : ∑ i, bit (x i) = (ones x).card := by
  simp only [bit,ones,Finset.card_filter]

private lemma single_mark (hx : Layer.single x) : ∑ i, mark (x i) = 1 := by
  obtain ⟨j,h⟩ := hx
  simp [mark,h]

/-- In a weak triple, each rank differs by at most one from the mean rank. -/
private lemma near (hx : Layer.single x) (hy : Layer.single y) (hz : Layer.single z)
    (e : (system ι).H x y z) :
    2 * (ones x).card ≤ (ones y).card + (ones z).card + 3 ∧
    (ones y).card + (ones z).card ≤ 2 * (ones x).card + 3 := by
  have hi : ∀ a b c, link a b c →
      2*bit a + mark a ≤ bit b + bit c + 2*(mark b + mark c) := by decide
  have lo : ∀ a b c, link a b c →
      bit b + bit c ≤ 2*bit a + (mark a + mark b + mark c) := by decide
  have A := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi _ _ _ (e i))
  have B := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lo _ _ _ (e i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,bits,single_mark hx,
    single_mark hy,single_mark hz] at A B
  omega

private lemma ranks (hx : Layer.single x) (hy : Layer.single y) (hz : Layer.single z)
    (e : (system ι).H x y z) (hxy : (ones x).card % 2 = (ones y).card % 2)
    (hyz : (ones y).card % 2 = (ones z).card % 2) :
    (ones x).card = (ones y).card ∧ (ones y).card = (ones z).card := by
  have a := near hx hy hz e
  have b := near hy hz hx (rot e)
  have c := near hz hx hy (rot (rot e))
  omega

/-- Two coincident marks force the third mark there too. Otherwise the
first two words differ at just the third mark, changing the rank. -/
private lemma shared (hx : Layer.single x) (hy : Layer.single y) (hz : Layer.single z)
    (e : (system ι).H x y z) (hxy : (ones x).card = (ones y).card)
    (t : ι) (u : x t = 2) (v : y t = 2) : z t = 2 := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  obtain ⟨k,hk⟩ := hz
  obtain rfl : t = i := (hi _).mp u
  obtain rfl : t = j := (hj _).mp v
  by_contra h
  have hne : t ≠ k := (hk _).not.mp h
  have away (p : ι) (hp : p ≠ k) : bit (x p) = bit (y p) := by
    by_cases ht : p = t
    · rw [ht,u,v]
    exact (show ∀ a b c, link a b c → a ≠ 2 → b ≠ 2 → c ≠ 2 → bit a = bit b by decide)
      _ _ _ (e p) ((hi _).not.mpr ht) ((hj _).not.mpr ht) ((hk _).not.mpr hp)
  rw [← bits,← bits,← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun i => bit (y i)) (Finset.mem_univ k)] at hxy
  have eq := Finset.sum_congr (s₁ := Finset.univ.erase k) rfl
    (fun p hp => away p (Finset.mem_erase.mp hp).1)
  rw [eq] at hxy
  exact (show ∀ a b c, link a b c → a ≠ 2 → b ≠ 2 → c = 2 → bit a ≠ bit b by decide)
    _ _ _ (e k) ((hi _).not.mpr hne.symm) ((hj _).not.mpr hne.symm) ((hk _).mpr rfl)
      (Nat.add_right_cancel hxy)

private lemma line (hx : Layer.single x) (hy : Layer.single y) (hz : Layer.single z)
    (e : (system ι).H x y z) (hxy : (ones x).card = (ones y).card)
    (hyz : (ones y).card = (ones z).card) (t : ι) :
    C3 (x t) (y t) (z t) :=
  (show ∀ a b c, link a b c → (a = 2 → b = 2 → c = 2) →
    (b = 2 → c = 2 → a = 2) → (c = 2 → a = 2 → b = 2) → C3 a b c by unfold C3; decide)
      _ _ _ (e t) (shared hx hy hz e hxy t) (shared hy hz hx (rot e) hyz t)
        (shared hz hx hy (rot (rot e)) (hxy.trans hyz).symm t)

private def side (x : Word ι) : Fin 2 := ⟨(ones x).card % 2,Nat.mod_lt _ (by decide)⟩
private def part (a : Fin 2) := ((Finset.univ : Finset (Word ι)).filter Layer.single).filter
  (fun x => side x = a)

variable {V : Global adm} {η : ℝ}

private lemma price_side (he : 0 ≤ η) (R : RankBound V η)
    (w : Word ι → ℝ) (hw : ∀ x, 0 ≤ w x) (a : Fin 2) :
    η * ∑ x ∈ part a, w x ≤ (system ι).price V w := by
  let r (x : Word ι) : Fin (Fintype.card ι + 1) :=
    ⟨(ones x).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  let t j := (part a).filter (fun x => r x = j)
  let v j := η * ∑ x ∈ t j, w x
  have elem {i x} (h : x ∈ t i) : Layer.single x ∧ (ones x).card % 2 = a.val ∧ r x = i := by
    simp only [t,part,Finset.mem_filter,Finset.mem_univ,true_and] at h
    exact ⟨h.1.1,congrArg Fin.val h.1.2,h.2⟩
  have e : ∑ j, v j = η * ∑ x ∈ part a, w x := by
    unfold v t
    rw [← Finset.mul_sum,Finset.sum_fiberwise]
  rw [← e,← independent_price V v (fun _ => mul_nonneg he
    (Finset.sum_nonneg fun x _ => hw x)),← cost_univ V (system ι) w]
  apply quotient V _ _ _ _ t _ hw (fun _ => Finset.subset_univ _)
  · intro i j k x y z hx hy hz h
    obtain ⟨px,ex,rfl⟩ := elem hx
    obtain ⟨py,ey,rfl⟩ := elem hy
    obtain ⟨pz,ez,rfl⟩ := elem hz
    obtain ⟨h₁,h₂⟩ := ranks px py pz h (ex.trans ey.symm) (ey.trans ez.symm)
    exact ⟨Fin.ext h₁,Fin.ext h₂⟩
  · intro i
    have one (x : t i) := (elem x.property).1
    choose p hp using one
    unfold v
    rw [← Finset.sum_coe_sort]
    have eq (x : t i) : (ones x.val).card = i.val := congrArg Fin.val (elem x.property).2.2
    exact R (block (system ι) (t i)) _ (fun x => hw x.val) Subtype.val p i.val
      Subtype.val_injective hp eq (fun x y z h => line (elem x.property).1 (elem y.property).1 (elem z.property).1 h
        ((eq x).trans (eq y).symm) ((eq y).trans (eq z).symm))

lemma price (he : 0 ≤ η) (R : RankBound V η) (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    η * ∑ i, ρ i ≤ 2 * (system ι).price V (mass ρ) := by
  have hw (x : Word ι) : 0 ≤ mass ρ x :=
    Finset.prod_nonneg fun i _ => digit_nonneg (hρ i) _
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => price_side he R _ hw a)
  rw [← Finset.mul_sum] at h
  unfold part at h
  rw [Finset.sum_fiberwise,single_sum] at h
  simpa using h

lemma powers (V : Global adm) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (system (Fin n)).price V (mass fun _ => r) ≤ K V (1/2) (1/2) r 0 ^ n := by
  induction n with
  | zero => exact ((system (Fin 0)).upper V (w := mass fun _ => r)
      (by simp [mass])).trans (by simp [mass])
  | succ n ih =>
    let d : Corner → ℝ := ![1/2,1/2,r,0]
    let X := evenModel.graph d ⟨0,by norm_num [d]⟩
    let Y (j : ℕ) := (system (Fin j)).graph (mass fun _ => r) (positive_mass _)
    have h : V.val (Y (n+1)) ≤ V.val (Signed.product X (Y n)) := by
      refine V.transport _ _ ⟨fun (x : Word (Fin (n+1))) =>
        ((x 0).castSucc,fun i : Fin n => x i.succ),?_,?_⟩
      · intro x y z e i
        cases i using Fin.cases with
        | zero => exact e.1
        | succ i => exact e.2 i
      · intro x
        have hx : d (x 0).castSucc = digit r (x 0) := by
          generalize x 0 = v
          fin_cases v <;> rfl
        change (d (x 0).castSucc).toNNReal *
          (mass (fun _ => r) (fun i : Fin n => x i.succ)).toNNReal =
          (mass (fun _ => r) x).toNNReal
        unfold mass
        rw [Fin.prod_univ_succ (n := n),hx,Real.toNNReal_mul (digit_nonneg hr _)]
    rw [V.multiply X (Y n) (Signed.product X (Y n)) rfl] at h
    rw [pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (evenModel.nonneg V _))
    rw [(system _).eq V (positive_mass _),(system _).eq V (positive_mass _),
      K,evenModel.eq V ⟨0,by norm_num⟩]
    exact h

end Shannon.Adm.OneMark
