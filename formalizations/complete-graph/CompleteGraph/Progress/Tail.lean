module

public import CompleteGraph.Progress.Rate
public import CompleteGraph.Progress.Data
public import CompleteGraph.Records

@[expose] public section

/-!
# A continuation from the last row of the finite table

The period of 72 segments can start at any of its vertices. Move
the last 15 segments to the beginning after dividing the argument
by three and doubling the time. Five further scalings put the right
endpoint just above the certified deficit at 512.
-/

noncomputable section
namespace Shannon.Complete
open Real Growth

namespace Growth.Curve

lemma rotate {a b u v : ℝ} (ha : b/3 ≤ a) (hb : a ≤ b)
    (h : Curve (b/3) a (2*v) u) (g : Curve a b u v) :
    Curve (a/3) a (2*u) u :=
  join (div_le_div_of_nonneg_right hb (by norm_num)) ha g.scale h

lemma scale_period {b v : ℝ} (h : Curve (b/3) b (2*v) v) (j : ℕ) :
    Curve ((b/3^j)/3) (b/3^j) (2*(2^j*v)) (2^j*v) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ,← div_div,pow_succ',mul_assoc 2 _ v]
    exact ih.scale

private def mid : Point := ⟨111535000000, 32681757857311478957852680⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

theorem period_tail : ∃ v : ℝ, 522.9 ≤ v ∧
    Curve ((0.111535/243)/3) (0.111535/243) (2*v) v := by
  have h := ((sound (show check first mid (links.take 57) = true by decide +kernel)
    ).resolve_left (by decide +kernel)).2
  have g := ((sound (show check mid last (links.drop 57) = true by decide +kernel)
    ).resolve_left (by decide +kernel)).2
  rw [show coord first.x = coord last.x / 3 by norm_num [coord,first,last,unit],
    show time first.t = 2 * time last.t by norm_num [time,first,last,den,unit]] at h
  have u := rotate (by norm_num [coord,mid,last,unit]) (by norm_num [coord,mid,last,unit]) h g
  refine ⟨2^5*time mid.t,by norm_num [time,mid,den,unit],?_⟩
  have e := scale_period u 5
  norm_num [coord,mid,unit] at e ⊢
  exact e

theorem tail_seed : deficit 512 ≤ 0.111535/243 := by
  have u := log_le_log (by norm_num) five_twelve.le
  have l := LogBounds.lower 3160826546 1000000000 1150833558397933 (by decide +kernel)
  norm_num at l u
  unfold deficit
  linarith only [l,u,LogBounds.ten.2]

end Growth.Curve

theorem lower_log_tail {n : ℕ} (hn : 512 ≤ n) :
    √10 * exp (-9.36 * ((n:ℝ)+10.9+1.125*log (((n:ℝ)+12.025)/524.025))^
      (-(log 3/log 2))) < k n := by
  have : NeZero n := ⟨by omega⟩
  rw [neg_mul,lower_iff]
  obtain ⟨v,start,H⟩ := Curve.period_tail
  have e := Curve.rate_log (by norm_num) H deficit deficit_anti decrease
    (by decide : 0 < 512) hn Curve.tail_seed (by norm_num : (0:ℝ) ≤ 10.9)
    (by push_cast; linarith)
  rw [show (n:ℝ)+10.9+1.125 = n+12.025 by ring] at e
  norm_num at e ⊢
  exact e

end Shannon.Complete
