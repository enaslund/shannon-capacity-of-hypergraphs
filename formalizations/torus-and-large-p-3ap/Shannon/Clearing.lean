module

public import Shannon.Funds

@[expose] public section

/-! # Checking the obligations at a column reading -/

namespace Shannon.Row
noncomputable section
open Set Alphabet Shannon.Tree

namespace Board
variable (C : Board) (p : Law) (r z : ℝ)

lemma ordinary_eq (hk : 2*p.k+p.Δ = 0) (X) :
    C.ordinary p r 1 z X = C.ordinary p r 0 z X := by
  unfold ordinary
  congr 2
  linarith only [hk]

variable [regime : Policy] (V : Prices)

def track (H F : Family) (v w l j : ℝ) : Stream where
  cost := C.value V p r v w l H F F j
  pos _ := C.value_nonneg V
  int a b := by
    let E := p.trial (C.W p r) H F (if C.shared then H else F) r C.τ v w l
    let d := p.origin r C.τ
    have h := (single V E).affine_int (1/2) (d+j) a b (by norm_num)
    convert h using 1
    ext z
    change (single V E) (d+z/2+j) = _
    rw [show d+z/2+j = 1/2*z+(d+j) by ring]

def lane (H F : Family) (v w l : ℝ) (paired : Bool) (j : ℝ) : Stream :=
  if paired then C.stream V p r v w l H F F else C.track p r V H F v w l j

variable {V C p r z} {v w l j : ℝ} {H F : Family}

lemma both_tracks (e : regime.split) (hh : Safe H) (hf : Safe F) :
    (C.track p r V H F v w l 0).pay 0 2 + (C.track p r V H F v w l 1).pay 0 2 ≤
      4*V.val full*quote V (p.screen H F r v w l) := by
  rw [Stream.pay,Stream.pay,← intervalIntegral.integral_add
    ((C.track p r V H F v w l 0).int _ _) ((C.track p r V H F v w l 1).int _ _)]
  refine le_trans (le_of_eq ?_) (C.total (p := p) (r := r) (v := v) (w := w) (l := l)
    (F := F) V hh hf)
  apply intervalIntegral.integral_congr
  exact fun _ _ => (C.separate V e).symm

end Board

namespace Ticket
variable (K : Ticket) (C : Board) (p : Law) (r j z x y : ℝ)

structure Clear : Prop where
  minus : z ≤ C.τ → K.test = .minus ∧ y ≤ p.rebate (flip r) (C.τ-z)
  plus : j=1 → p.edge C.τ ≤ twice z → K.test = .plus ∧
    y ≤ p.rebate r ((twice z-p.edge C.τ)/4)
  lo : j=0 → z ≤ C.h₀ → K.route = .low ∧ x ≤ p.Q r C.τ z
  hi : C.h ≤ z → K.route = .high ∧ x ≤ p.R r C.τ z
  left : j=0 → z+C.l₁ ≤ C.u → if C.shared then K.test = .leg ∧ y ≤ C.M₀ z
    else K.route = .low ∧ x ≤ C.M₀ z
  right : j=1 → z+C.l₀ ≤ C.u → if C.shared then K.test = .leg ∧ y ≤ C.M₁ z
    else K.route = .low ∧ x ≤ C.M₁ z
  mid : C.l₀+C.l₁ ≤ twice z → if C.shared then
      K.test = .plus ∧ K.twin = false ∧ y ≤ C.M z
    else K.route = .high ∧ x ≤ C.M z

variable {K C p r j z x y} {F H : Family} {X : Tree}

lemma Clear.aux (d : K.Clear C p r j z x y) (h : Monotone H)
    (a : K.test.use H y (if K.twin then j else 1) X) : C.Aux p r H j z X := by
  constructor
  · intro hz
    obtain ⟨e,b⟩ := d.minus hz
    rw [e] at a
    exact room_mono h b a
  · intro hj hz
    obtain ⟨e,b⟩ := d.plus hj hz
    rw [e] at a
    exact room_mono h b (a (by simp [hj]))
  · intro hs hj hz
    have e := d.left hj hz
    rw [ite_eq_left hs] at e
    rw [e.1] at a
    exact room_mono h e.2 a
  · intro hs hj hz
    have e := d.right hj hz
    rw [ite_eq_left hs] at e
    rw [e.1] at a
    exact room_mono h e.2 a
  intro hs hz
  have e := d.mid hz
  rw [ite_eq_left hs] at e
  rw [e.1,e.2.1] at a
  exact room_mono h e.2.2 (a rfl)

lemma Clear.tail (d : K.Clear C p r j z x y) (h : Monotone F) (hk : 2*p.k+p.Δ = 0)
    (a : K.route.use C p r z F x X) : C.Tail p r F F j z X := by
  constructor
  · intro hj hz
    obtain ⟨e,b⟩ := d.lo hj hz
    rw [e] at a
    exact room_mono h b a
  · intro hz
    obtain ⟨e,b⟩ := d.hi hz
    rw [e] at a
    exact room_mono h b a
  · intro hs hj hz
    have e := d.left hj hz
    simp only [hs,Bool.false_eq_true,ite_false] at e
    rw [e.1] at a
    exact room_mono h e.2 a
  · intro hs hj hz
    have e := d.right hj hz
    simp only [hs,Bool.false_eq_true,ite_false] at e
    rw [e.1] at a
    rw [Board.ordinary_eq _ _ _ _ hk]
    exact room_mono h e.2 a
  intro hs hz
  have e := d.mid hz
  simp only [hs,Bool.false_eq_true,ite_false] at e
  rw [e.1] at a
  exact room_mono h e.2 a

variable [regime : Policy] {V : Prices} {R : Rates} {a s v w l : ℝ} {paired : Bool}

theorem collect (h : Funds V H F R a s) (hk : 2*p.k+p.Δ = 0)
    (f : C.Fits p v w) (hx : -0.5 < x) (hy : -0.5 < y) (mt : K.twin → paired)
    (hj : j=0 ∨ j=1)
    (tk : ∀ i, (if K.twin then i=0 ∨ i=1 else i=j) →
      C.Takes p l i z ∧ K.Clear C p r i z x y) :
    a*(s*K.price R x y - (s-1)*K.forgone) ≤ C.lane p r V H F v w l paired j z := by
  apply le_trans (K.budget R h.ha h.hs x y)
  have u := K.route.offer h C p r z hx
  have ha := K.test.claim_nonneg R K.twin y h.hs
  by_cases ht : K.twin = true
  · rw [Board.lane,ite_eq_left (mt ht),ht]
    rw [ht] at ha
    simp only [ht,ite_true] at tk
    obtain ⟨a₀,b₀⟩ := tk 0 (by simp)
    obtain ⟨a₁,b₁⟩ := tk 1 (by simp)
    exact Board.together V f a₀ a₁ ha ((K.test.pair h hy).weaken
      (fun _ e => b₀.aux h.hm (by simpa only [ht,ite_true] using e))
      (fun _ e => b₁.aux h.hm (by simpa only [ht,ite_true] using e)))
      (u.weaken fun _ e => ⟨b₀.tail h.fm hk e,b₁.tail h.fm hk e⟩)
  obtain ⟨aj,bj⟩ := tk j (by simp [ht])
  have e := Bool.eq_false_iff.mpr ht
  rw [e] at ha ⊢
  have hh := Board.alone V f aj ha ((K.test.offer h 1 hy).weaken
    fun _ u => bj.aux h.hm (by simpa only [e,Bool.false_eq_true,ite_false] using u))
    (u.weaken fun _ e => bj.tail h.fm hk e)
  cases paired
  · exact hh
  exact hh.trans (Board.one V hj)

end Ticket
end
end Shannon.Row
