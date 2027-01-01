module

public import F2Corners.Recycling
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Tactic.FieldSimp

/-!
# Type classes

A type is represented by a single word u. Its class consists of the
reorderings of u. A projection of letters gives a map of type classes
with equal fibers. Thus ratios of ordinary class sizes give all the
conditional counts needed below.
-/

@[expose] public section
noncomputable section
namespace F2Corners
open scoped Classical
open Fintype Equiv Filter Topology Real

variable {J T U : Type}

/-- Words of the same type as u. -/
structure Word (u : J → T) where
  val : J → T
  order : ∃ e : Perm J, u ∘ e = val

namespace Word

variable {u : J → T}

@[ext] lemma ext {v w : Word u} (h : v.val = w.val) : v = w := by
  cases v; cases w; congr

def arrange (u : J → T) (e : Perm J) : Word u := ⟨u ∘ e, e, rfl⟩

instance (u : J → T) : Nonempty (Word u) := ⟨arrange u 1⟩

lemma exists_arrange (w : Word u) : ∃ e, arrange u e = w :=
  w.order.imp fun _ h => ext h

instance (u : J → T) [Fintype J] : Fintype (Word u) :=
  Fintype.ofSurjective (arrange u) exists_arrange

def map (g : T → U) (w : Word u) : Word (g ∘ u) :=
  ⟨g ∘ w.val, by obtain ⟨e, he⟩ := w.order; exact ⟨e, by rw [← he]; rfl⟩⟩

def permute (u : J → T) (e : Perm J) : Perm (Word u) where
  toFun w := ⟨w.val ∘ e, by
    obtain ⟨a, ha⟩ := w.order; exact ⟨e.trans a, by rw [← ha]; rfl⟩⟩
  invFun w := ⟨w.val ∘ e.symm, by
    obtain ⟨a, ha⟩ := w.order; exact ⟨e.symm.trans a, by rw [← ha]; rfl⟩⟩
  left_inv w := ext <| funext fun j => congrArg w.val (e.apply_symm_apply j)
  right_inv w := ext <| funext fun j => congrArg w.val (e.symm_apply_apply j)

lemma move (v w : Word u) : ∃ e, permute u e v = w := by
  obtain ⟨a, rfl⟩ := exists_arrange v
  obtain ⟨b, rfl⟩ := exists_arrange w
  exact ⟨b.trans a.symm, ext <| funext fun j => congrArg u (a.apply_symm_apply (b j))⟩

variable [Fintype J]

private lemma uniform {I : Type} [Fintype I] (p : I → Word u)
    (act : Perm J → Perm I) (h : ∀ e x, p (act e x) = permute u e (p x)) (v : Word u) :
    card (Word u) * card {x // p x = v} = card I := by
  have aux (w : Word u) : card {x // p x = w} = card {x // p x = v} := by
    obtain ⟨e, he⟩ := move w v
    exact card_congr ((act e).subtypeEquiv fun x => by rw [h, ← he, Equiv.apply_eq_iff_eq])
  rw [← card_congr (sigmaFiberEquiv p), card_sigma]
  simp [aux]

/-- Number of possible completions of one projected word. -/
def fan (u : J → T) (g : T → U) : ℕ :=
  card {w : Word u // map g w = arrange (g ∘ u) 1}

lemma card_fiber (g : T → U) (v : Word (g ∘ u)) :
    card {w : Word u // map g w = v} = fan u g := by
  obtain ⟨e, he⟩ := move v (arrange (g ∘ u) 1)
  exact card_congr ((permute u e).subtypeEquiv fun w => by
    change map g w = v ↔ permute (g ∘ u) e (map g w) = _
    rw [← he, Equiv.apply_eq_iff_eq])

lemma card_mul_fan (u : J → T) (g : T → U) :
    card (Word (g ∘ u)) * fan u g = card (Word u) :=
  uniform (map g) (permute u) (fun _ _ => rfl) _

lemma fan_pos (u : J → T) (g : T → U) : 0 < fan u g :=
  Nat.pos_of_ne_zero fun h => by
    have hh := card_mul_fan u g
    rw [h, mul_zero] at hh
    exact (card_pos (α := Word u)).ne hh

lemma log_fan (u : J → T) (g : T → U) :
    log (fan u g) = size (Word u) - size (Word (g ∘ u)) := by
  have := fan_pos u g
  unfold size
  rw [← card_mul_fan u g, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  ring

end Word

/-- Number of occurrences of a letter. -/
def hist [Fintype J] (u : J → T) (b : T) := card {i // u i = b}

lemma word_of_hist [Fintype J] {u v : J → T} (h : ∀ b, hist v b = hist u b) :
    ∃ w : Word u, w.val = v := by
  let e := fun b => equivOfCardEq (show card {i // v i = b} = card {i // u i = b} from h b)
  exact ⟨⟨v, ofFiberEquiv e, funext (ofFiberEquiv_map e)⟩, rfl⟩

variable [Fintype J]

namespace Word

/-- A permutation fixing the word permutes the positions of each
letter separately. -/
private def stabilizer (u : J → T) :
    {e : Perm J // arrange u e = arrange u 1} ≃ (∀ b, Perm {i // u i = b}) where
  toFun e b := e.val.subtypeEquiv fun i => by
    have he : u (e.val i) = u i := congrFun (congrArg val e.property) i
    rw [he]
  invFun p := ⟨ofFiberEquiv p, ext (funext (ofFiberEquiv_map p))⟩
  left_inv x := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv p := by
    funext b
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

lemma multinomial [Fintype T] (u : J → T) :
    card (Word u) * ∏ b, (hist u b).factorial = (card J).factorial := by
  have h := uniform (arrange u) (fun e => (Equiv.mulRight e)) (fun _ _ => rfl) (arrange u 1)
  rw [card_congr (stabilizer u), card_pi, card_perm] at h
  simpa only [card_perm, hist] using h

lemma size_eq [Fintype T] (u : J → T) :
    size (Word u) = log (card J).factorial - ∑ b, log (hist u b).factorial := by
  have h := congrArg (fun n : ℕ => log n) (multinomial u)
  rw [Nat.cast_mul, Nat.cast_prod, log_mul (by positivity)
    (Finset.prod_ne_zero_iff.mpr fun b _ => by positivity),
    log_prod fun _ _ => by positivity] at h
  exact eq_sub_of_add_eq h

end Word

/-- Unnormalized entropy, so a multiplicity c contributes c log c. -/
def entropy [Fintype T] (u : J → T) :=
  (card J : ℝ) * log (card J) - ∑ b, (hist u b : ℝ) * log (hist u b)

/-- Repeat every position n times before taking reorderings. -/
def rep (n : ℕ) (u : J → T) : Fin n × J → T := u ∘ Prod.snd

lemma hist_rep (n : ℕ) (u : J → T) (b : T) : hist (rep n u) b = n * hist u b := by
  let e : {p // rep n u p = b} ≃ Fin n × {i // u i = b} :=
    ⟨fun p => (p.1.1, ⟨p.1.2, p.2⟩), fun p => ⟨(p.1, p.2.1), p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  unfold hist
  rw [card_congr e, card_prod, card_fin]

lemma hist_sum [Fintype T] (u : J → T) : ∑ b, hist u b = card J := by
  rw [← card_congr (sigmaFiberEquiv u), card_sigma]
  rfl

/-- Subtract the linear term common to all pieces of a multinomial. -/
private def scaled (c n : ℕ) : ℝ :=
  log (n * c).factorial / n - c * (log n - 1)

private lemma scaled_lim (c : ℕ) :
    Tendsto (scaled c) atTop (𝓝 ((c : ℝ) * log c)) := by
  by_cases hc : c = 0
  · unfold scaled
    simp [hc]
  have hn : Tendsto (fun n : ℕ => n * c) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hc)) tendsto_id
  have ht := ((Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).comp hn).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 (0 : ℝ)) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => (log 2 + log c) / n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((ht.add ((hl.add h0).const_mul (1 / 2 : ℝ))).add
    (tendsto_const_nhds (x := (c : ℝ) * log c)))
  simp only [zero_add, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hpos
  simp only [Function.comp_apply, Stirling.log_stirlingSeq_formula, scaled, Nat.cast_mul]
  rw [log_div (by positivity) (by positivity), log_exp, log_mul (x := 2) (by norm_num)
    (by positivity), log_mul (x := (n : ℝ)) (by positivity) (by positivity)]
  field_simp
  ring

/-- The method of types, for arbitrary finite alphabets. -/
theorem type_limit [Fintype T] (u : J → T) :
    Tendsto (fun n : ℕ => size (Word (rep n u)) / n) atTop (𝓝 (entropy u)) := by
  apply ((scaled_lim (card J)).sub (tendsto_finsetSum Finset.univ
    fun b _ => scaled_lim (hist u b))).congr'
  apply Eventually.of_forall
  intro n
  simp only [Word.size_eq, card_prod, card_fin, hist_rep, scaled, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum, hist_sum]
  ring

end F2Corners
