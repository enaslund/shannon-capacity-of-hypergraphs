module

public import Corners.Trial.Rule

/-! # Splitting the mass on a translated mesh -/

public section
noncomputable section
namespace Corners.Trial
open MeasureTheory Set Real Coding

variable {p m : ℕ} {f : ℝ → ℝ} {r : ℝ → ℝ → ℝ}

lemma point_sum (hf : Bell f) (hm : 0 < m) (a : ℝ) :
    Summable (fun z => f (point m a z)) :=
  summable_of_sum_le (fun _ => (hf.pos _).le)
    fun s => mesh one_pos hm hf a 0 s fun _ _ => Subsingleton.elim _ _

lemma class_bound (hp : 0 < p) (hm : 0 < m) (hpm : p.Coprime m)
    (hf : Bell f) (hr : Rule p f r) (a b : ℝ) (z : ℤ)
    (s : Finset ℤ) (hs : ∀ w ∈ s, (w : ZMod p) = z ∧ (w : ZMod m) = z) :
    ∑ w ∈ s, f (point m a w) * r (point m a w) b ≤
      atomMass (fun w => f (point m a w))
        (fun w => ((w : ZMod p),(w : ZMod m))) (z,z) := by
  let k := ⌊point m a z / p⌋
  let t := point m a z - p*k
  have ht : t ∈ Ico (0:ℝ) p := by
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀' (by positivity : 0 < (p:ℝ))).mp (Int.floor_le _))
    · have h := (div_lt_iff₀' (by positivity : 0 < (p:ℝ))).mp (Int.lt_floor_add_one (point m a z / p))
      unfold t k
      linarith
  let φ (j : ℤ) := z + p*m*(j-k)
  have hi : Function.Injective φ := by
    intro i j e
    have h : i-k = j-k := mul_left_cancel₀ (by positivity : (p:ℤ)*m ≠ 0)
      (add_left_cancel e)
    omega
  have he (j) : point m a (φ j) = t+p*j := by
    unfold t φ point
    push_cast
    field_simp
    ring
  have hi' (w) (hw : w ∈ s) : φ (Function.invFun φ w) = w := by
    have hp' := ((ZMod.intCast_eq_intCast_iff z w p).mp (hs _ hw).1.symm).dvd
    have hm' := ((ZMod.intCast_eq_intCast_iff z w m).mp (hs _ hw).2.symm).dvd
    obtain ⟨i,hi⟩ := hpm.isCoprime.mul_dvd hp' hm'
    apply Function.invFun_eq
    exact ⟨i+k,by unfold φ; rw [add_sub_cancel_right,← hi]; ring⟩
  have hs' := hr.bound t ht b (s.image (Function.invFun φ))
  apply le_trans _ (le_trans hs' ?_)
  · have hinj : InjOn (Function.invFun φ) s :=
      fun i h j h' e => (hi' i h).symm.trans ((congrArg φ e).trans (hi' j h'))
    rw [Finset.sum_image hinj]
    exact Finset.sum_le_sum fun w hw => by rw [← he,hi' w hw]
  · apply (hf.series (by positivity : 0 < (p:ℝ)) t).tsum_le_tsum_of_inj φ hi _
      _ (atom_sum (point_sum hf hm a) _ _).summable
    · intro w _
      split
      · exact (hf.pos _).le
      · exact le_rfl
    · intro j
      rw [← he]
      simp [φ]

lemma Rule.congr (hr : Rule p f r) (hm : 0 < m) (t a : ℝ) {z w : ℤ}
    (e : (z : ZMod m) = w) : r t (point m a z) = r t (point m a w) := by
  obtain ⟨k,hk⟩ := ((ZMod.intCast_eq_intCast_iff w z m).mp e.symm).dvd
  have h : z = w + m*k := by linarith
  rw [show point m a z = point m a w + k by rw [h]; unfold point; push_cast; field_simp; ring]
  exact hr.periodic _ _ _

theorem factor [NeZero m] {I : Type} (hp : 0 < p) (hpm : p.Coprime m) (hf : Bell f) (hr : Rule p f r)
    (T : Axis → I → ℤ) (a : Axis → ℝ) (l : Axis) :
    ∃ w v : I → ℝ, Cost (reduce p T l) (reduce m T l) w ∧
      Cost (context (reduce p T) (reduce m T) l) (T l) v ∧
      ∀ i, w i * v i =
        f (point m (a l) (T l i)) *
        r (point m (a l) (T l i)) (point m (a (l+1)) (T (l+1) i)) / ((m:ℝ)/p + 2*f 0) := by
  have hm := NeZero.pos m
  have hf₀ := hf.pos 0
  refine Coding.split (T l) (context (reduce p T) (reduce m T) l) ?_ (fun z => f (point m (a l) z)) (fun _ => hf.pos _)
    (point_sum hf hm _) (by positivity)
    (mesh hp hm hf _) (fun i z => f (point m (a l) z) *
      r (point m (a l) z) (point m (a (l+1)) (T (l+1) i))) ?_ ?_ ?_
  · intro i j h; exact ⟨congrArg Prod.fst h,congrFun (congrArg Prod.snd h) l⟩
  · exact fun i z => mul_nonneg (hf.pos _).le (hr.nn _ _)
  · intro i j h
    funext z
    rw [hr.congr hm _ _ (show (T (l+1) i : ZMod m) = T (l+1) j from
      congrFun (congrArg Prod.snd h) (l+1))]
  · exact fun _ => class_bound hp hm hpm hf hr _ _ _

end Corners.Trial
