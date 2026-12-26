module

public import Shannon.Weights
public import Shannon.Endpoint

@[expose] public section

/-!
# Valuation estimates for the capset target

Choose the valuation at C₃ independently of that at S₂. The ordered,
signed and ternary sections are evaluations of this same functional.
-/

noncomputable section
namespace Shannon.Target

open Tensor Six Set

def ordered : Model (Fin 2) := ⟨S2,by unfold S2; decide⟩
def signed : Model (Fin 3) := ⟨Ak 2, Ak_diag 2⟩
def ternary : Model (Fin 3) := ⟨C3,C3_diag⟩

def cap : Graph := ternary.graph ![1,1,1] ⟨0,by norm_num⟩

variable (V : Global cap)

def S (a b : ℝ) := ordered.price V ![a,b]
def A (a b c : ℝ) := signed.price V ![a,b,c]
def K (a b c : ℝ) := ternary.price V ![a,b,c]

def u := 64 + K V 64 64 8
def z := S V (u V) (64 + u V/2)

theorem exact_cap : V.val cap = capacity C3 := by
  apply V.exact_unweighted
  change ∀ i : Fin 3, _
  intro i
  fin_cases i <;> simp [cap, Model.graph]

theorem ordered_value (a b : ℝ) (hb : 0 < b) : S V a b = Binary.S V a b := by
  rw [S, ordered.eq V ⟨1,hb⟩]
  apply Binary.value V hb
  have he : (fun i : Fin 2 => (![a,b] i).toNNReal) =
      (fun i : Fin 2 => if i = 0 then a.toNNReal else b.toNNReal) := by
    funext i
    fin_cases i <;> rfl
  simp [Model.graph,Weighted.sun,ordered,he]

theorem section_one : (fun a => S V a 1) = Binary.s V := by
  funext a
  rw [ordered_value V _ _ zero_lt_one, Binary.section_one]

theorem bounds : SunBounds (fun a => S V a 1) := by
  rw [section_one]
  exact Binary.bounds V

private lemma pos₂ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ i : Fin 2, 0 ≤ ![a,b] i := by
  intro i
  fin_cases i <;> assumption

private lemma pos₃ {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∀ i : Fin 3, 0 ≤ ![a,b,c] i := by
  intro i
  fin_cases i <;> assumption

lemma S_scale (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    S V a b = b * S V (a/b) 1 := by
  rw [ordered_value V _ _ hb, Binary.homogeneity V ha hb, ordered_value V _ _ zero_lt_one]

lemma S_mono (a : ℝ) (ha : 0 ≤ a) : MonotoneOn (S V a) (Ici 0) := by
  intro b hb c hc h
  apply ordered.mono V (pos₂ ha hc)
  intro i
  fin_cases i
  · exact le_rfl
  · exact h

lemma S_convex (a : ℝ) (ha : 0 ≤ a) : ConvexOn ℝ (Ici 0) (S V a) := by
  refine ⟨convex_Ici _, ?_⟩
  intro b hb c hc r t hr ht he
  simp only [smul_eq_mul]
  apply ordered.mix V (pos₂ ha hb) (pos₂ ha hc) hr ht
  intro i
  fin_cases i
  · change a ≤ r*a + t*a
    rw [← add_mul,he,one_mul]
  · exact le_rfl

lemma A_swap (a b c : ℝ) : A V a b c = A V a c b := by
  let swap : Fin 3 → Fin 3 := ![0,2,1]
  have aux (r s : ℝ) : A V a r s ≤ A V a s r := by
    have perm : ∀ i, ![a,s,r] (swap i) = ![a,r,s] i := by
      intro i
      fin_cases i <;> rfl
    by_cases h : ∃ i, 0 < ![a,r,s] i
    · have h' : ∃ i, 0 < ![a,s,r] i := by
        obtain ⟨i,hi⟩ := h
        exact ⟨swap i, by rw [perm]; exact hi⟩
      rw [A,A,signed.eq V h,signed.eq V h']
      exact V.transport _ _ ⟨swap,
        show ∀ i j k, Ak 2 (swap i) (swap j) (swap k) → Ak 2 i j k by
          unfold swap Ak; decide, fun i => congrArg Real.toNNReal (perm i)⟩
    · rw [A,Model.price,dite_eq_right h]
      exact signed.nonneg V _
  exact le_antisymm (aux b c) (aux c b)

lemma A_mono (a b c d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : b ≤ d) (he : c ≤ e) : A V a b c ≤ A V a d e := by
  apply signed.mono V (pos₃ ha (hb.trans hd) (hc.trans he))
  intro i
  fin_cases i
  · exact le_rfl
  · exact hd
  · exact he

lemma A_mix (a b c d e r t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hr : 0 ≤ r) (ht : 0 ≤ t) (h : r+t=1) :
    A V a (r*b+t*d) (r*c+t*e) ≤ r*A V a b c + t*A V a d e := by
  apply signed.mix V (pos₃ ha hb hc) (pos₃ ha hd he) hr ht
  intro i
  fin_cases i
  · change a ≤ r*a + t*a
    rw [← add_mul,h,one_mul]
  · exact le_rfl
  · exact le_rfl

lemma K_upper (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    K V a b c ≤ a+b+c := by
  refine (ternary.upper V (pos₃ ha hb hc)).trans ?_
  simp [Fin.sum_univ_succ,add_assoc]

lemma K_lower (a b : ℝ) (ha : 0 ≤ a) : 2*a ≤ K V a a b := by
  rcases ha.eq_or_lt with h | h
  · rw [← h,mul_zero]
    exact ternary.nonneg V _
  let G := ternary.graph ![a,a,b] ⟨0,h⟩
  let w (i : Fin 2) (_ : Fin 1) : Fin 3 := ![0,1] i
  have hw : IsCode G.val.H w := by
    change IsCode C3 w
    unfold w IsCode C3
    decide
  have hbound := V.code_bound G (by decide : 0 < 1) w hw
  rw [K,ternary.eq V ⟨0,h⟩]
  simpa [G, Model.graph, w, Fin.sum_univ_two, max_eq_left ha, two_mul] using hbound

lemma ordinary_bounds : 192 ≤ u V ∧ u V ≤ 200 := by
  unfold u
  constructor <;> linarith [K_lower V 64 8 (by norm_num),
    K_upper V 64 64 8 (by norm_num) (by norm_num) (by norm_num)]
private def unitAtom := Signed.atom 1 (by norm_num)
private def twoAtoms := Signed.pair false unitAtom unitAtom

private lemma unit_price : V.val unitAtom = 1 := by
  simp [unitAtom,V.atom_value]

private def reading : Weighted.Reading (Signed.pair true twoAtoms unitAtom).val cap.val where
  word := fun
    | .inl (.inl _) => (0 : Fin 3)
    | .inl (.inr _) => (1 : Fin 3)
    | .inr _ => (2 : Fin 3)
  projects := by
    rintro ((_ | _) | _) ((_ | _) | _) ((_ | _) | _) <;>
      simp [twoAtoms,unitAtom,Signed.pair,Signed.atom,Weighted.pair,Weighted.atom,
        cap,Model.graph,ternary,C3]
  weights := by
    rintro ((_ | _) | _) <;>
      simp [twoAtoms,unitAtom,Signed.pair,Signed.atom,Weighted.pair,Weighted.atom,
        cap,Model.graph,ternary]

lemma two : S V 2 1 ≤ capacity C3 := by
  have X : V.val twoAtoms = 2 := by
    rw [V.additive unitAtom unitAtom _ rfl,unit_price]
    norm_num
  have h := V.sun_pair (X := twoAtoms) (Y := unitAtom) (a := 2) (b := 1)
    (ha := by norm_num) (by rw [X]; norm_num) (by rw [unit_price]; norm_num)
  have he := Binary.value V (a := 2) (b := 1) (g := Signed.sun 2 1 (by norm_num))
    zero_lt_one (by simp [Signed.sun])
  rw [ordered_value V _ _ zero_lt_one, ← he, ← exact_cap V]
  exact h.trans (V.transport _ _ reading)

private def copies : Projection twoAtoms.val
    (signed.graph ![1,1,1] ⟨0,by norm_num⟩).val (fun _ => unitAtom.val) where
  map := fun (i : Fin 3) _ => if i = 0 then Sum.inl () else Sum.inr ()
  projects := by
    change ∀ i j k : Fin 3, _
    intro i j k _ _ _
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [twoAtoms,unitAtom,Signed.pair,Signed.atom,Weighted.pair,Weighted.atom,
        signed,Model.graph,Ak]
  within := fun _ _ _ _ _ => trivial
  weights := by
    change ∀ i : Fin 3, _
    intro i _
    fin_cases i <;> rfl

lemma A_total : A V 1 1 1 ≤ 2 := by
  have h := V.quotient twoAtoms (signed.graph ![1,1,1] ⟨0,by norm_num⟩)
    (fun _ => unitAtom) copies (by
      change ∀ i : Fin 3, _
      intro i
      rw [unit_price]
      change ((![1,1,1] i : ℝ).toNNReal : ℝ) ≤ 1
      fin_cases i <;> norm_num)
  rw [V.additive unitAtom unitAtom twoAtoms rfl,unit_price] at h
  rw [A,signed.eq V ⟨0,by norm_num⟩]
  norm_num at h
  exact h

lemma A_eq {a b c : ℝ} (ha : 0 < a) :
    A V a b c = V.val (Signed.signed a.toNNReal b.toNNReal c.toNNReal
      (Real.toNNReal_pos.mpr ha)) := by
  rw [A,signed.eq V ⟨0,ha⟩]
  congr 1
  apply Subtype.ext
  have h : (fun i : Fin 3 => (![a,b,c] i).toNNReal) =
      (fun i : Fin 3 => if i = 0 then a.toNNReal else
        if i = 1 then b.toNNReal else c.toNNReal) := by
    funext i
    fin_cases i <;> rfl
  simp [Signed.signed,Weighted.signed,Model.graph,signed,h]

lemma step (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    A V a (S V t (1+a*t)) (S V t 1) ≤ S V t 1 * A V a 1 1 := by
  have e : 0 < (1+a*t) := by positivity
  have h := V.signed_step t.toNNReal a.toNNReal 1 1 (Real.toNNReal_pos.mpr ht)
    (Real.toNNReal_pos.mpr ha) (by norm_num) (by norm_num)
  have left := Binary.value V (a := t) (b := 1+a*t) e
    (g := Signed.sun (t.toNNReal*1) (t.toNNReal*a.toNNReal+1)
      (by simp [Real.toNNReal_pos, ht]))
    (by rw [Real.toNNReal_add (by norm_num : (0:ℝ) ≤ 1) (mul_pos ha ht).le,
      Real.toNNReal_mul ha.le]; simp [Signed.sun,add_comm,mul_comm])
  have right := Binary.value V (a := t) (b := 1) zero_lt_one
    (g := Signed.sun t.toNNReal 1 (Real.toNNReal_pos.mpr ht)) (by simp [Signed.sun])
  rw [A_eq V ha,A_eq V ha,ordered_value V _ _ e,ordered_value V _ _ zero_lt_one,← left,← right]
  simpa only [mul_one,Real.toNNReal_one] using h

/-- The required endpoint laws are consequences of the simultaneous
valuation, with no hypothesis about the capset construction. -/
theorem endpointLaws : EndpointLaws (S V) (A V) where
  sun_unit t ht := (le_max_right _ _).trans ((bounds V).lower t ht)
  sun_single a _ := ordered.lower V ![a,0] 0
  sun_total := ((bounds V).upper 1 zero_le_one).trans (by norm_num)
  sun_scale := S_scale V
  signed_unit a _ := signed.lower V ![a,1,1] 1
  signed_single a _ := signed.lower V ![a,0,0] 0
  signed_total := A_total V
  signed_scale a b _ hb := by
    rw [A,A,← signed.scale V _ hb.le]
    apply congrArg (signed.price V)
    funext i
    fin_cases i <;> simp [mul_div_cancel₀ _ hb.ne']
  signed_convex := by
    refine ⟨convex_Ici _,?_⟩
    intro a ha b hb r t hr ht h
    simp only [smul_eq_mul]
    apply signed.mix V (pos₃ ha zero_le_one zero_le_one) (pos₃ hb zero_le_one zero_le_one) hr ht
    intro i
    fin_cases i <;> simp [h]
  signed_mono a b c ha hb he := A_mono V a b b c c ha hb hb he he
  average a b c ha hb hc := by
    have h := A_mix V a b c c b (1/2) (1/2) ha hb hc hc hb
      (by norm_num) (by norm_num) (by norm_num)
    rw [A_swap V a c b,show 1/2*b+1/2*c = (b+c)/2 by ring,
      show 1/2*c+1/2*b = (b+c)/2 by ring] at h
    linarith
  quotient := step V

/-- The two geometric estimates needed in addition to the row derivations. -/
structure Geometry : Prop where
  seven : A V 12 (S V (u V) (80 + K V 40 40 6))
    (S V (u V) (120 + K V 20 20 2)) ≤ capacity C3 ^ 7
  flags : ∃ g : ℝ, 0 ≤ g ∧
    (let M := A V 12 (24 + 12*0.5833) (24 + 12*0.5833)
     let R := 36*M + 8*S V 4 (S V 2 (S V 1 g))
     A V 96 R R / 4096 ≤ g) ∧
    capacity C3 / 3 * S V (7*172*g/128) 1 ≤ ((u V-64)/128)^172

lemma markedInput (G : Geometry V) : MarkedInput (capacity C3) (u V) (S V) (A V) (K V) where
  subadd a b c d e f ha hb hc hd he hf := by
    apply ternary.combine V (pos₃ ha hb hc) (pos₃ hd he hf)
    intro i
    fin_cases i <;> exact le_rfl
  scale a b c r _ _ _ hr := by
    rw [K,K,← ternary.scale V _ hr]
    apply congrArg (ternary.price V)
    funext i
    fin_cases i <;> rfl
  binary a b ha _ := K_lower V a b ha
  binary_only a ha := le_antisymm
    (by linarith [K_upper V a a 0 ha ha le_rfl]) (K_lower V a 0 ha)
  ordinary_eq := rfl
  quotient := G.seven

theorem inputs (G : Geometry V) (sun : 1.5833 ≤ capacity S2) :
    CapsetInput (capacity C3) (u V) (z V) (S V) (A V) where
  ordinary := (ordinary_bounds V).1
  arm := rfl
  sunflower := by
    rw [ordered_value V _ _ zero_lt_one,Binary.section_one]
    exact sun.trans (Binary.dominate V)
  zero := by
    have h := (bounds V).upper 0 le_rfl
    exact le_antisymm (by simpa using h) ((endpointLaws V).sun_unit 0 le_rfl)
  two := two V
  retain a b _ _ := ordered.lower V ![a,b] 0
  scale := S_scale V
  monotone := S_mono V
  first := (bounds V).convex
  second := S_convex V
  relax x y a b := A_mono V 12 x y a b (by norm_num)
  swap a b _ _ := A_swap V 12 b a
  convex a b c d r t := A_mix V 12 a b c d r t (by norm_num)
  endpoint := (endpointLaws V).endpoint
  marked := (markedInput V G).marked
  projection := G.flags

end Shannon.Target
