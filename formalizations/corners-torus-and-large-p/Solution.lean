module

public import Corners.Behrend.Corner
public import Corners.Behrend.Protocol
public import Corners.Circle.Sharp
public import Corners.Circle.Strip
public import Corners.Pairs
public import Corners.Products
public import Corners.Lattice.Selector
public import Corners.FixedDimension
public import Corners.Lattice.Truncate
public import Corners.Hex.Value
public import Corners.Gaussian.Strict
public import Corners.Coding.Moduli
public import Corners.Asymptotic.Gain
public import Corners.Binary.Strict
public import Corners.Integer.Steps
public import Corners.Transfer.Colorings

/-! # Corners on the torus and over prime fields -/

public section
namespace Corners
open MeasureTheory Filter Topology

/-- The capacity is a limit at each fixed prime. -/
theorem capacity_limit (p : ℕ) (hp : Nat.Prime p) :
    Tendsto (fun n : ℕ => (r p n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (theta p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact growth p

/-- Transfer at finite dimension, valid for any modulus coprime to q. -/
theorem transfer {p q d : ℕ} (hp : 0 < p) (hc : q.Coprime p)
    {S : Block d} (hS : MeasurableSet S) (h : Steps q S) (k : ℕ) :
    (p:ℝ)^(2*(k*d)) * volume.real S ^ k / (1 + (↑(k*d):ℝ) * (p:ℝ)^2) ≤ r p (k*d) := by
  have : NeZero p := ⟨hp.ne'⟩
  exact finite_grid hS h hc k

/-- The outer lower and upper limits use primes, with n already sent to infinity. -/
theorem comparison :
    cSum ≤ cLift ∧ cLift ≤ liminf ratio primes ∧
    liminf ratio primes ≤ limsup ratio primes ∧ limsup ratio primes ≤ 1 :=
  ⟨sum_le_lift,prime_bounds⟩

/-- Reversing the limits gives zero, with a different answer if the root is omitted. -/
theorem order_of_limits :
    (∀ n : ℕ, 0 < n → Tendsto (fun p : ℕ => (r p n : ℝ) ^ (n⁻¹ : ℝ) / (p:ℝ)^2)
      primes (𝓝 0)) ∧
    Tendsto (fun p : ℕ => (r p 1:ℝ) / (p:ℝ)^2) primes (𝓝 0) ∧
    ∀ n : ℕ, 2 ≤ n → Tendsto (fun p : ℕ => (r p n:ℝ) / (p:ℝ)^2) primes atTop := by
  have h : primes ≤ atTop := inf_le_left
  refine ⟨fun _ hn => (fixed_root hn).mono_left h,?_,fun _ hn => (fixed_unrooted hn).mono_left h⟩
  simpa using (fixed_root (n := 1) one_pos).mono_left h

/-- Products are permitted even if the two dilations differ. -/
theorem block_products (d e : ℕ) :
    v₀ d * v₀ e ≤ v₀ (d+e) ∧ v d * v e ≤ v (d+e) ∧ w d * w e ≤ w (d+e) :=
  ⟨Product.common d e,Product.sums d e,Product.corners d e⟩

/-- The complete-corner supremum is also a limit. -/
theorem corner_lifting : Tendsto (fun d : ℕ => w d ^ (d⁻¹ : ℝ)) atTop (𝓝 cLift) :=
  Product.corner_limit

/-- Matching exponential rates for a common section and arbitrary lifts. -/
theorem sum_lifting :
    cSum = Real.sqrt 3 / 2 ∧
    Tendsto (fun d : ℕ => v d ^ (d⁻¹ : ℝ)) atTop (𝓝 (Real.sqrt 3 / 2)) ∧
    Tendsto (fun d : ℕ => v₀ d ^ (d⁻¹ : ℝ)) atTop (𝓝 (Real.sqrt 3 / 2)) :=
  ⟨sum_exact, sum_limit common_le (fun _ => le_rfl), sum_limit (fun _ => le_rfl) common_le⟩

/-- The lattice rate is exactly the rate for a common section, dimension by dimension. -/
theorem lattice_rate :
    (∀ d : ℕ, 0 < d → alpha d = v₀ d ^ (d⁻¹ : ℝ)) ∧
    Tendsto alpha atTop (𝓝 (Real.sqrt 3 / 2)) := by
  refine ⟨fun _ hd => alpha_eq hd,sum_lifting.2.2.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (alpha_eq hd).symm

/-- The probability is invariant under every linear change of lattice coordinates. -/
theorem change_of_basis {d : ℕ} (L : Vec d ≃L[ℝ] Vec d) (K : Set (Vec d)) :
    gamma (L '' K) = gamma K :=
  gamma_linear L K

/-- For three sections, the full sum event has measure I on their three images. -/
theorem section_probability {d : ℕ} {a b c : Torus d → Vec d}
    (ha : Lift 1 a) (hb : Lift 1 b) (hc : Lift 1 c) :
    volume {z : Torus d × Torus d | a z.1 + b z.2 = c (z.1+z.2)} =
      volume (sumsIn (Set.range a) (Set.range b) (Set.range c)) :=
  section_triples ha hb hc

/-- Conversely, three fundamental domains of the same lattice give
three sections. The covolume in these coordinates is the volume of A. -/
theorem domain_probability {d : ℕ} {L : Vec d ≃L[ℝ] Vec d} {A B C : Set (Vec d)}
    (hA : Fundamental L A) (hB : Fundamental L B) (hC : Fundamental L C) :
    ∃ a b c : Torus d → Vec d, Lift 1 a ∧ Lift 1 b ∧ Lift 1 c ∧
      Set.range a = L '' A ∧ Set.range b = L '' B ∧ Set.range c = L '' C ∧
      volume.real {z : Torus d × Torus d | a z.1 + b z.2 = c (z.1+z.2)} =
        volume.real (sumsIn A B C) / volume.real A ^ 2 := by
  obtain ⟨a,ha,ea⟩ := hA.to_lift
  obtain ⟨b,hb,eb⟩ := hB.to_lift
  obtain ⟨c,hc,ec⟩ := hC.to_lift
  exact ⟨a,b,c,ha,hb,hc,ea,eb,ec,domain_triples ha hb hc ea eb ec⟩

/-- The boundedness restriction in the definition of v costs nothing. -/
theorem unbounded_lifts {d q : ℕ} {a b c : Torus d → Vec d} {S : Block d}
    (hq : 0 < q) (hm : MeasurableSet S) (ma : Measurable a) (mb : Measurable b) (mc : Measurable c)
    (ha : ∀ x i, (a x i : UnitAddCircle) = q • x i)
    (hb : ∀ x i, (b x i : UnitAddCircle) = q • x i)
    (hc : ∀ x i, (c x i : UnitAddCircle) = q • x i)
    (e : ∀ x y, (x,y) ∈ S → a x + b y = c (x+y)) : volume.real S ≤ v d :=
  without_bound hq hm ma mb mc ha hb hc e

/-- The same assertion for a common measurable representative. -/
theorem unbounded_common {d : ℕ} {a : Torus d → Vec d} {S : Block d}
    (hm : MeasurableSet S) (ma : Measurable a) (ha : ∀ x i, (a x i : UnitAddCircle) = x i)
    (e : ∀ x y, (x,y) ∈ S → a x + a y = a (x+y)) : volume.real S ≤ v₀ d :=
  common_without_bound hm ma ha e

/-- A hexagonal domain beats the product of two intervals. -/
theorem hexagon :
    let K := {x : Vec 2 | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}
    let H := {x : Vec 2 | x 0 ∈ Set.Ico (-1) 1 ∧ x 1 ∈ Set.Ico (-1) 1 ∧ x 0+x 1 ∈ Set.Ico (-1) 1}
    volume.real K = 3 ∧ gamma K = 7/12 ∧ H =ᵐ[volume] K ∧ Tiles H ∧
    Set.BijOn (fun x => project 2 ![x 0,(x 0-x 1)/3]) H Set.univ ∧
    gamma H = 7/12 ∧ (3/4:ℝ)^2 < 7/12 ∧ 7/12 ≤ v₀ 2 := by
  obtain ⟨v,g,h⟩ := Hex.value
  exact ⟨v,g,Hex.boundary,Hex.tiles,⟨Set.mapsTo_univ _ _,Hex.inj,Hex.surj⟩,h,by norm_num,
    h ▸ Hex.tiles.bound⟩

/-- The sharp Euclidean inequality for three sets of finite volume. -/
theorem ball_comparison {d : ℕ} (hd : 0 < d) {A B C : Set (Vec d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (fA : volume A ≠ ⊤) (fB : volume B ≠ ⊤) (fC : volume C ≠ ⊤) :
    volume.real (sumsIn A B C) ≤ ballRatio d *
      (volume.real A * volume.real B * volume.real C)^(2/3:ℝ) :=
  Riesz.sharp hd ⟨hA,fA⟩ ⟨hB,fB⟩ ⟨hC,fC⟩

/-- The exact spherical cap formula, also valid in dimension one. -/
theorem ball_formula (n : ℕ) :
    ballRatio (n+1) = 3 * volume.real (unitDisk n) / volume.real (unitDisk (n+1)) *
      ∫ t in (1/2:ℝ)..1, (Real.sqrt (1-t^2))^n := by
  rw [Riesz.disk_unit,Riesz.disk_unit]
  exact Ball.formula n

/-- The ball is an upper bound for all choices of dilation and lifts. -/
theorem ball_ceiling (d : ℕ) (hd : 0 < d) : v d ≤ ballRatio d ∧ ballRatio d ≤ beta^d :=
  ⟨ball_upper hd,Ball.bound hd⟩

/-- Matching upper and lower estimates up to absolute constants. -/
theorem sum_bounds (d : ℕ) (hd : 2 ≤ d) :
    beta^d / (4 * Real.sqrt d) ≤ ballRatio d ∧ ballRatio d ≤ 6 * beta^d / Real.sqrt d ∧
    ballRatio d / 256 ≤ v₀ d ∧ v₀ d ≤ v d :=
  ⟨(Ball.ratio_bounds hd).1,(Ball.ratio_bounds hd).2,common_ball d hd,common_le d⟩

/-- The two lattices are the inverse images of zero and of j(G)
under reduction modulo one after the linear map L. -/
theorem selector {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ} (hd : 2 ≤ d)
    {s : Fin d → G} (hs : AddSubgroup.closure (Set.range s) = ⊤) :
    ∃ (L : Vec d ≃L[ℝ] Vec d) (j : G →+ Torus d) (E : Set (Vec d)),
      let f := (project d).comp L.toLinearEquiv.toLinearMap.toAddMonoidHom
      let Γ := j.range.comap f
      Function.Injective j ∧ Nonempty (Γ ⧸ (f.comp Γ.subtype).ker ≃+ G) ∧
      volume.real (L ⁻¹' Set.univ.pi fun _ => Set.Ico 0 1) = 8 * volume.real (unitDisk d) ∧
      (∀ g u, project d (L u) = j g → u ≠ 0 →
        (Fintype.card G:ℝ)^(-1 / (d:ℝ)) < Real.sqrt (∑ i, (u i)^2)) ∧
      MeasurableSet E ∧ Set.InjOn (fun u => project d (L u)) E ∧
      (∀ u ∈ E, (∑ i, (u i)^2) ∈ Set.Icc (Real.exp (-6/d)) 1) ∧
      volume.real (unitDisk d) ^ 2 * ballRatio d / 4 ≤ volume.real (sumsIn E E E) := by
  rw [Riesz.disk_unit]
  obtain ⟨L,j,E,hj,hv,hg,hm,hi,hr,h⟩ := Lattice.selector hd hs
  refine ⟨L,j,E,hj,Lattice.quotient L j hj,hv,fun g u he hu => ?_,hm,hi,fun u hu => ?_,h⟩
  · rw [← Ball.rad_sq,Real.sqrt_sq (Ball.rad_nn _)]
    exact hg g u he hu
  · rw [← Ball.rad_sq]
    exact hr u hu

/-- A layer of controlled measure with short Euclidean steps. -/
theorem short_layer {d : ℕ} {a b : Torus d → Vec d} {S : Block d}
    (ha : Measurable a) (hb : Measurable b) (hm : MeasurableSet S)
    (step : ∀ x y t, (x,y) ∈ S → (x+t,y) ∈ S → (x,y+t) ∈ S →
      a (x+t) - a x = b (y+t) - b y)
    {B L η : ℝ} (hl : 0 ≤ L) (hη : 0 < η)
    (bound : ∀ z ∈ S, (∑ i, (a z.1 i - b z.2 i)^2) ∈ Set.Icc B (B+L)) :
    ∃ K ⊆ S, MeasurableSet K ∧ volume.real S / (1 + L/η^2) ≤ volume.real K ∧
      ∀ x y t, (x,y) ∈ K → (x+t,y) ∈ K → (x,y+t) ∈ K →
        Real.sqrt (∑ i, (a (x+t) i - a x i)^2) < η :=
  energy_shell ha hb hm step hl hη bound

/-- Representatives other than the canonical ones give the same corner-lifting rate. -/
theorem free_lifts : cFree = cLift :=
  free_eq

/-- Consistency for the two translated vertices suffices up to a null set. -/
theorem two_vertices {d q : ℕ} {a b : Torus d → Vec d} {S : Block d}
    (hm : MeasurableSet S) (ha : Lift q a) (hb : Lift q b)
    (e : ∀ x y h, (x+h,y) ∈ S → (x,y+h) ∈ S → a (x+h) + b y = a x + b (y+h)) :
    ∃ (c : Torus d → Vec d) (T : Block d), Lift q c ∧ MeasurableSet T ∧ T ⊆ S ∧
      volume T = volume S ∧ ∀ x y, (x,y) ∈ T → a x + b y = c (x+y) :=
  consistent hm ha hb e

/-- All three one-dimensional suprema are attained at three quarters. -/
theorem dimension_one : v₀ 1 = 3/4 ∧ v 1 = 3/4 ∧ w 1 = 3/4 :=
  Halves.exact_one

/-- The strip from Section 5 lifts corners but has no consistent sum lifts. -/
theorem different_conditions :
    let S : Block 1 := {z | rep (z.1 0) ∈ Set.Ioo 0 (3/4:ℝ) ∧
      rep (z.2 0) ∈ Set.Ioo 0 (3/4:ℝ) ∧ |rep (z.1 0)-rep (z.2 0)| < 1/8}
    MeasurableSet S ∧ Steps 1 S ∧ ¬ Sums S :=
  ⟨strip_meas,strip_steps,strip_no_sum⟩

/-- The group may have mixed cyclic factors and fewer than d generators. -/
theorem finite_group {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ} (hd : 2 ≤ d)
    {s : Fin d → G} (hs : AddSubgroup.closure (Set.range s) = ⊤) :
    (Fintype.card G:ℝ)^2 * beta^d * Real.sqrt d /
      (1024 * (d + 30*(Fintype.card G:ℝ)^(2/(d:ℝ)))) ≤ groupR G :=
  finite_abelian hd hs

/-- This estimate also works over composite moduli. -/
theorem finite_dimension (p n : ℕ) (hp : 0 < p) (hn : 2 ≤ n) :
    (p:ℝ)^(2*n) * beta^n * Real.sqrt n / (1024 * (n + 30*(p:ℝ)^2)) ≤ r p n := by
  have : NeZero p := ⟨hp.ne'⟩
  exact finite_lower p n hn

/-- The grid and cyclic versions of the bound, including the logarithmic factor. -/
theorem behrend :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      c * (N:ℝ)^2 * Real.logb 2 N ^ (1/4:ℝ) *
        (2:ℝ)^(-(2 * Real.sqrt (2 * Real.logb 2 (1/beta))) * Real.sqrt (Real.logb 2 N)) ≤ minR N :=
  Behrend.lower

/-- Exactly-N with a k-bit message and two one-bit replies. -/
theorem communication :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, Exactly N k ∧
      (k:ℝ) + 2 ≤ 2 * Real.sqrt (2 * Real.logb 2 (1/beta)) * Real.sqrt (Real.logb 2 N) +
        3/4 * Real.logb 2 (Real.logb 2 N) + C :=
  Behrend.communication

/-- The grid exponent follows from the corner condition alone, both as a limsup
and as an explicit eventual upper bound. -/
theorem grid_exponent :
    limsup (fun N : ℕ => Real.logb 2 ((N:ℝ)^2 / minR N) / Real.sqrt (Real.logb 2 N)) atTop ≤
      2 * Real.sqrt (2 * Real.logb 2 (1/cLift)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      Real.logb 2 ((N:ℝ)^2 / minR N) / Real.sqrt (Real.logb 2 N) ≤
        2 * Real.sqrt (2 * Real.logb 2 (1/cLift)) + ε :=
  ⟨Behrend.exponent, Behrend.exponent_eventually⟩

/-- A discrete law indexed by its distinct triples, with natural-logarithm entropy. -/
theorem two_stages {I : Type} {p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (P : I → ℝ) (hn : ∀ i, 0 ≤ P i) (hs : HasSum P 1)
    (he : Summable (fun i => -P i * Real.log (P i)))
    (T : Fin 3 → I → Fin k → ℤ) (L : Fin 3 → I → ℤ)
    (ht : ∀ i, T 0 i + T 1 i + T 2 i = 0) (hl : ∀ i, L 0 i + L 1 i + L 2 i = 0)
    (hi : Function.Injective (fun i l => T l i)) :
    let X (l : Fin 3) (i : I) (j : Fin k) := (T l i j : ZMod p)
    entropy P - 2 * maxAxis (fun l => condEntropy P (L l) (X l)) -
      2 * maxAxis (fun l => condEntropy P (T l) (fun i => (X l i,fun a => L a i))) ≤
        k * Real.log (theta p) :=
  Coding.two_stage (T := T) (L := L) hp hk hn hs he ht hl hi

/-- The CRT bound for finite-entropy triples. For symmetric laws all
three costs in the average are the same. -/
theorem residue_cost {I : Type} {p : ℕ} (hp : 0 < p) (P : ℕ → I → ℝ) (W : ℕ → Fin 3 → I → ℤ)
    (h : ∀ᶠ m in primes, (∀ i, 0 ≤ P m i) ∧ HasSum (P m) 1 ∧
      Summable (fun i => -P m i * Real.log (P m i)) ∧
      (∀ i, W m 0 i + W m 1 i + W m 2 i = 0) ∧ Function.Injective (fun i l => W m l i)) :
    liminf (fun m => residueRate p m (P m) (W m)) primes ≤ Real.log (theta p) :=
  Coding.moduli hp P W h

/-- The Gaussian weight inequality, written with the density expanded.
The next coordinate supplies the phase on each axis, in cyclic order. -/
theorem trial_weights {p : ℕ} (hp : 0 < p) {v M : ℝ} (hv : 0 < v)
    (r : ℝ → ℝ → ℝ) (hm : AEMeasurable (Function.uncurry r))
    (hn : ∀ t a, 0 ≤ r t a) (hb : ∀ t a, r t a ≤ M)
    (hper : ∀ t a (k : ℤ), r t (a+k) = r t a)
    (he : ∀ t ∈ Set.Ico (0:ℝ) p, ∀ a,
      ∑' k : ℤ, gaussian v (t+p*k) * r (t+p*k) a = ∑' k : ℤ, gaussian v (t+p*k)) :
    let F := fun z : ℝ × ℝ =>
      let u := -(z.1+z.2)
      (gaussian v z.1 * r z.1 z.2 * (gaussian v z.2 * r z.2 u) *
        (gaussian v u * r u z.1)) ^ (2/3:ℝ)
    Integrable F ∧ (∫ z, F z) ≤ ratio p :=
  Gauss.normalized hp hv hm hn hb hper he

/-- The explicit positive gain holds for every odd modulus, including odd primes. -/
theorem odd_gain (p : ℕ) (hp : Odd p) (v : ℝ) (hv : 0 < v) :
    let g := 4 * Real.exp (-3*Real.pi^2*v) * (∫ t in (p:ℝ)/2..p, gaussian v t)
    0 < g ∧ g ≤ Real.log (ratio p / beta) ∧ beta < ratio p := by
  obtain ⟨h,k⟩ := Gauss.explicit_gain hp hv
  exact ⟨h,k,Gauss.strict_odd hp⟩

/-- Strict improvement over the sum-lifting constant at every prime. -/
theorem strict_gain (p : ℕ) (hp : Nat.Prime p) : beta < ratio p := by
  rcases hp.eq_two_or_odd with rfl|h
  · exact Binary.strict_two
  · exact Gauss.strict_odd (Nat.odd_iff.mpr h)

/-- Explicit binary bound Θ_∠(2) > 3.465 from the 6-by-5 table in Appendix B. -/
theorem binary_gain : (693:ℝ)/200 < theta 2 :=
  Binary.binary

/-- The one-sided asymptotic, including the leading constant. -/
theorem large_prime_gain (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ (p : ℕ) in primes, beta + (6 * Real.sqrt 3 / (6:ℝ)^(1/4:ℝ) - ε) *
      Real.exp (-(Real.pi*Real.sqrt (3/2))*p) / Real.sqrt (p:ℝ) ≤ ratio p :=
  Gauss.large_prime he

/-- Three measurable colorings of the torus. Points whose phases fall
outside their prescribed sets are left uncolored and cannot occur in S. -/
theorem transfer_colors {A : Type} [Fintype A] {d : ℕ} {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    {π : ∀ n, ZMod (m n) →+ Torus d}
    (hw : ∀ f : Torus d → ℝ, Continuous f →
      Tendsto (fun n => (∑ x, f (π n x)) / (m n:ℝ)) atTop (𝓝 (∫ x, f x)))
    (C : ∀ n, Fin 3 → ZMod (m n) → A) (ok : A → A → A → Prop)
    (D : Fin 3 → A → Set (Torus d)) (hc : ∀ i a, IsClosed (D i a))
    (hD : ∀ n i z, π n z ∈ D i (C n i z))
    {b : ℝ} (hb : ∀ n, b ≤ allowedFraction (C n) ok) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (ξ ζ : Torus d) (F : Fin 3 → Torus d → A) (S : Block d),
      0 < q ∧ (∀ i a, MeasurableSet {x | F i x = a}) ∧
      MeasurableSet S ∧ b-ε ≤ volume.real S ∧
      ∀ x y, (x,y) ∈ S → ok (F 0 x) (F 1 y) (F 2 (x+y)) ∧
        ξ + q • x ∈ D 0 (F 0 x) ∧ ζ + q • y ∈ D 1 (F 1 y) ∧
        ξ + ζ + q • (x+y) ∈ D 2 (F 2 (x+y)) :=
  Transfer.colorings (π := π) hw C ok D hc hD hb hε

/-- The largest integer rate with exact sums of bounded lifts. -/
theorem integer_sum_lifting : IsGreatest (intRates @IntSums) cSum :=
  integer_sum

/-- The largest integer rate with small corner steps. -/
theorem integer_corner_lifting : IsGreatest (intRates @IntSteps) cLift :=
  integer_corner

end Corners
