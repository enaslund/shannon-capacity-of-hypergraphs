module

public import Shannon

public section
namespace Shannon
open Filter Topology MeasureTheory

/-- The extremal function has the capacity as its exponential growth rate. -/
theorem cyclic_rate (m : ℕ) [NeZero m] :
    Tendsto (fun n => (addRothNumber (Finset.univ : Finset (Fin n → ZMod m)) : ℝ) ^ (n⁻¹ : ℝ))
      atTop (𝓝 (capacity (P m))) :=
  roth_rate m

/-- The uniform bound includes composite odd moduli. -/
theorem odd_capacity (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    0.584400 * (m : ℝ) < capacity (P m) :=
  (all_moduli m hm h).1

/-- A set above the stated threshold exists at every sufficiently large length. -/
theorem large_ap_free_sets (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Set (Fin n → ZMod m), S.Finite ∧ ThreeAPFree S ∧
      (0.584400 * (m : ℝ)) ^ n < S.ncard := by
  have h' : 3 ≤ (m : ℝ) := by exact_mod_cast h
  exact large_sets_of_lt_capacity (by linarith) (odd_capacity m hm h)

/-- The lower limit along primes. -/
theorem large_prime_lower : 0.584400 < liminf normalized throughPrimes := by
  obtain ⟨r,hr,hs⟩ := exists_between split_rate
  apply hr.trans_le
  apply prime_lower
  intro m hm h
  have : NeZero m := ⟨by omega⟩
  exact odd_witness_rate hm (by linarith) hs

/-- A single torus set gives an ordering on every translated odd grid.
The dimension is independent of the modulus. -/
theorem common_odd_grids :
    ∃ d : ℕ, 0 < d ∧ ∃ E : Set (Torus d), MeasurableSet E ∧ (0.584400:ℝ)^d < volume.real E ∧
      ∀ (m : ℕ) [NeZero m], Odd m →
        (∀ t, Reducible (grid (m := m) t ⁻¹' E)) ∧
        OrderedList m d ⌈(m:ℝ)^d * volume.real E⌉₊ := odd_witness (by norm_num) split_rate

/-- The shared test, wide midpoint and paired midpoint estimates. -/
theorem finite_modulus_bounds (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    0.584265 * (m : ℝ) + 0.020 * min 1 (0.0014*(m:ℝ)) < capacity (P m) ∧
    0.581283 * (m : ℝ) + 0.0365 ≤ capacity (P m) ∧
    0.58128 * (m : ℝ) + (if m % 4 = 1 then 0.065 else 0.068) ≤ capacity (P m) ∧
    0.5805185349 * (m : ℝ) + (if m % 4 = 1 then 0.216 else 0.272) ≤ capacity (P m) := by
  obtain ⟨hu,ha⟩ := all_moduli m hm h
  obtain ⟨a,b,c,_⟩ := additions hu ha
  exact ⟨a,b,c,ha⟩

/-- Further additive estimates from the overlapping recursions. -/
theorem overlap_bounds (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    0.583031 * (m : ℝ) + 0.041 ≤ capacity (P m) ∧
    0.583104 * (m : ℝ) + 0.047 ≤ capacity (P m) ∧
    0.583336 * (m : ℝ) + 0.040 ≤ capacity (P m) ∧
    0.583441 * (m : ℝ) + 0.030 ≤ capacity (P m) ∧
    0.583610 * (m : ℝ) + 0.013 ≤ capacity (P m) ∧
    0.583875 * (m : ℝ) + 0.0044 ≤ capacity (P m) := by
  obtain ⟨hu,ha⟩ := all_moduli m hm h
  exact (additions hu ha).2.2.2

/-- Uniform refinements of the joint, signed and apex corrections,
and the sharper alignment and reset comparisons. -/
theorem overlap_refinements (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    let t := min 1 (0.0014*(m:ℝ))
    0.58342502 * (m:ℝ) + 0.022 < capacity (P m) ∧
    0.58344102 * (m:ℝ) + 0.030 < capacity (P m) ∧
    0.583875 * (m:ℝ) + 0.0067 < capacity (P m) ∧
    0.584001 * (m:ℝ) + max 0.0007 (0.0082*t) < capacity (P m) ∧
    0.584113 * (m:ℝ) + max 0.0012 (0.017*t) < capacity (P m) ∧
    0.584265 * (m:ℝ) + max 0.0017 (0.020*t) < capacity (P m) := by
  obtain ⟨hu,ha⟩ := all_moduli m hm h
  have hp : 0.5805185349 * (m:ℝ) + 0.216 ≤ capacity (P m) := by
    split at ha <;> linarith only [ha]
  have h₁ := Nat.cast_nonneg (α := ℝ) m
  have h₂ := min_le_right (1:ℝ) (0.0014*m)
  simp only [add_max,max_lt_iff]
  repeat' apply And.intro
  all_goals linarith only [hu,hp,h₁,h₂]

/-- The two ordered lists, with the size rounded up in each dimension. -/
theorem ordered_planes_and_cubes (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    OrderedList m 2 ⌈(17-6*Real.sqrt 2)/28 * (m:ℝ)^2⌉₊ ∧
    OrderedList m 3 ⌈543161644601/3083246208000 * (m:ℝ)^3⌉₊ := by
  have : NeZero m := ⟨by omega⟩
  exact ⟨plane_list hm,cube_list hm⟩

/-- The full size of any such list contributes to the capacity bound. -/
theorem ordered_list_bound {m d n : ℕ} [NeZero m] (hd : 0 < d) (h : OrderedList m d n) :
    (n : ℝ) ≤ capacity (P m) ^ d :=
  h.bound hd

/-- The exact one-dimensional maximum and a rational plane on the 101-grid. -/
theorem line_and_plane :
    (∀ m n : ℕ, Odd m → (OrderedList m 1 n ↔ 2*n ≤ m+1)) ∧
    (∀ n : ℕ, n ≤ 3113 → OrderedList 101 2 n) := by
  refine ⟨?_,fun _ => GridExample.plane_101⟩
  intro m n hm
  have : NeZero m := ⟨by obtain ⟨k,hk⟩ := hm; omega⟩
  exact line_size hm

/-- The continuous plane permits ordinary removal at the exact stated area. -/
theorem reducible_plane :
    ∃ E : Set (Torus 2), MeasurableSet E ∧ Reducible E ∧
      volume.real E = (17-6*Real.sqrt 2)/28 := removable_plane

/-- The weighted square and cube bounds. -/
theorem weighted_bounds (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    0.304836484 * (m : ℝ)^2 < capacity (P m)^2 ∧
    0.176606601 * (m : ℝ)^3 < capacity (P m)^3 :=
  weighted h (odd_capacity m hm h)

/-- Any interval of this length works, including intervals that wrap around zero. -/
theorem interval_quotient (m n : ℕ) (hm : Odd m) (lo : m < 2*n) (hi : 10*n ≤ 7*m)
    (a : ZMod m) :
    m/2 + 0.091 * (n - m/2) < capacity (induced (arc m n a)) :=
  interval_gain hm lo hi a

/-- The convex grid estimate and its improvement at relative length 59/100. -/
theorem pooled_intervals (m n : ℕ) (hm : Odd m) (hn : 0 < n) (a : ZMod m) :
    (∀ e : ℝ, 0 < e → e ≤ 1/4 → (m:ℝ)*(1+e) ≤ 2*n →
      (1 + pooledGain e)/2 * m < capacity (induced (arc m n a))) ∧
    (59*m ≤ 100*n → 0.51233 * (m:ℝ) < capacity (induced (arc m n a))) := by
  refine ⟨fun _ he hs hl => (IntervalWitness.pooled he hs).transfer hm hn hl a,fun h => ?_⟩
  have : 59*(m:ℝ) ≤ 100*n := by exact_mod_cast h
  exact IntervalWitness.cube.transfer hm hn (by linarith) a

/-- Both comparisons for the interval with 59 points. Every point of
the original interval is itself a proper midpoint. -/
theorem interval_101 (a : ZMod 101) :
    let X := capacity (induced (arc 101 59 a))
    (35*X^2 + 101*X + 39697 ≤ X^3 ∧ 35*X + 865 ≤ X^2 ∧ 51.765 < X) ∧
    ∀ y ∈ arc 101 59 a, ∃ x ∈ arc 101 59 a, ∃ z ∈ arc 101 59 a, x ≠ z ∧ x+z = y+y :=
  ⟨Example.example_bound a,every_midpoint a⟩

/-- Each mixed target has its own simultaneous prices. The numerical bounds
are on the two target capacities and the individual intervals. -/
theorem mixed_cubes (a b : ZMod 101) :
    let X := induced (arc 101 55 a)
    let Y := induced (arc 101 59 b)
    51.15053 < capacity X ∧ 51.81235 < capacity Y ∧
    103.0916 < capacity (disjoint X Y) ∧ 2656.89 < capacity (paired X Y) ∧
    (∃ x y, capacity X ≤ x ∧ capacity Y ≤ y ∧ CubePrices x y ∧
      x + y ≤ capacity (disjoint X Y)) ∧
    (∃ x y, capacity X ≤ x ∧ capacity Y ≤ y ∧ CubePrices x y ∧
      x * y = capacity (paired X Y)) := by
  exact Example.mixed_cubes a b

/-- An ordered quotient retains the full sum of the label weights
up to a polynomial factor in the word length. -/
theorem ordered_weights {α : Type} [Fintype α] {H : Weak α} {r : α → ℕ}
    (h : ∀ x, H x x x) (ord : DirectedOrder H r) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (n : ℕ) :
    (∃ (ι : Type) (_ : Fintype ι) (x : ι → Fin n → α),
      IsCode H x ∧ (∑ a, w a)^n ≤ (n+1:ℝ)^Fintype.card α * ∑ j, ∏ t, w (x j t)) ∧
    (∀ {ι : Type} [Fintype ι] {x : ι → Fin n → α}, IsCode H x →
      (∑ j, ∏ t, w (x j t)) ≤ (∑ a, w a)^n) := by
  classical
  refine ⟨ord.weighted w n,?_⟩
  intro ι _ x hx
  let W (y : Fin n → α) := ∏ t, w (y t)
  calc
    _ = ∑ y ∈ Finset.univ.image x, W y := (Finset.sum_image (hx.injective h).injOn).symm
    _ ≤ ∑ y, W y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => Finset.prod_nonneg fun t _ => hw (y t))
    _ = _ := by
      rw [show (∑ a, w a)^n = ∏ _i : Fin n, ∑ a, w a by simp, Fintype.prod_sum]

/-- One multiplicative price per finite relation, exact at the target.
An ordered quotient may keep an arbitrary additional factor. -/
theorem finite_prices (T : Graph) :
    ∃ W : Graph → ℝ, W T = T.cap ∧
      (∀ G, G.cap ≤ W G ∧ W G ≤ Fintype.card G) ∧
      (∀ G F, W (G ⊠ F) = W G * W F) ∧
      ∀ {ι : Type} [Fintype ι] {G : Graph} {B : ι → Graph} {f : ∀ i, B i → G} {r : ι → ℕ},
        G.Blocks B f r → (∑ i, W (B i)) ≤ W G ∧ (∑ i, (B i).cap) ≤ G.cap ∧
          ∀ F : Graph, (∑ i, (F ⊠ B i).cap) ≤ (F ⊠ G).cap := by
  obtain ⟨V,hV⟩ := Valuation.exists_at T
  refine ⟨V.val,hV,V.bounds,V.multiply,?_⟩
  intro ι _ G B f r h
  exact ⟨V.quotient h,h.sum_le,fun F => (h.prod F).sum_le⟩

/-- The unconditional torus bound, with a witness using a power of two. -/
theorem torus_lower :
    0.583100 < cT ∧
    ∃ d s : ℕ, 0 < d ∧ ∃ E : Set (Torus d), MeasurableSet E ∧ Lifts (2^s) E ∧
      (0.583100 : ℝ)^d < volume.real E :=
  ⟨torus_rate,dyadic_lifts (by norm_num) joint_rate⟩

/-- Both unconditional bounds for symmetric density on the integers. -/
theorem rotation_bounds :
    0.582920 < cT ∧ IntegerRate 0.582920 ∧ IntegerRate 0.583100 := by
  have h : 0.582920 < cT := lt_trans (by norm_num) torus_rate
  exact ⟨h,integer_rate h.le,integer_rate torus_rate.le⟩

/-- One may prescribe any dense rotation in each sufficiently large dimension. -/
theorem prescribed_rotations {R δ : ℝ} (hR : R ≤ cT) (hδ : 0 < δ) (hδ' : δ < R) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : Torus n, Generic θ →
      ∃ (A : Set ℤ) (b : ℝ), HasDensity A b ∧ (R-δ)^n ≤ b ∧ RotationSet θ δ A :=
  rotations hR hδ hδ'

/-- The finite Behrend estimate and its logarithmic consequence. -/
theorem behrend_bounds :
    (∃ C : ℝ, 0 < C ∧ ∀ N n : ℕ, 0 < N → 0 < n →
      (N:ℝ) * (C * 0.583100^n) ≤
        (1+16*n*((N:ℝ)^((n:ℝ)⁻¹))^2) * rothNumberNat N) ∧
    limsup loss atTop ≤ Real.sqrt (8*Real.logb 2 (1/cT)) :=
  ⟨behrend_power (by norm_num) torus_rate,behrend_limit⟩

/-- Unconditional interval recursion, with a common projection and a finite removal rule. -/
theorem torus_interval_bound {e : ℝ} (he : 0 < e) (hs : e ≤ 0.4) :
    ∃ n k s : ℕ, 0 < n ∧ ∃ A : Set (Torus n), MeasurableSet A ∧
      (∀ x ∈ A, ∀ i, ∃ t ∈ Set.Ioo (-e) 1,
        ((t/2 : ℝ) : UnitAddCircle) = (2^k : ℕ) • x i) ∧
      (∀ F : Finset (Torus n), ↑F ⊆ A → F.Nonempty →
        ∃ y ∈ F, ∀ x ∈ F, ∀ z ∈ F, x+z=y+y → (2^s : ℕ) • x = (2^s : ℕ) • y) ∧
      ((1 + 0.091 * e) / 2)^n < volume.real A := by
  obtain ⟨n,k,s,hn,A,ha,hk,ho,hv⟩ := interval_witness he hs
  refine ⟨n,k,s,hn,A,ha,hk,?_,hv⟩
  intro F hu hF
  obtain ⟨y,hy,h⟩ := Staged.expose ho id F hF
  exact ⟨y,hy,fun x hx z hz e => h x hx z hz ⟨hu hx,hu hy,hu hz,e⟩⟩

/-- Measurable potentials for the linear gain, the pooled convex
estimate and the two-coordinate test at width 0.18. -/
theorem torus_interval_prices :
    (∀ e : ℝ, 0 < e → e ≤ 0.4 → ArcWitness (angular (-e) 1) ((1 + 0.091*e)/2)) ∧
    (∀ e : ℝ, 0 < e → e ≤ 1/4 → ArcWitness (angular (-e) 1) ((1 + pooledGain e)/2)) ∧
    ArcWitness (angular (-0.18) 1) 0.51233 := by
  exact ⟨fun _ => IntervalWitness.linear,fun _ => IntervalWitness.pooled,IntervalWitness.cube⟩

/-- A witness transfers to every odd grid, with no endpoint rounding loss. -/
theorem interval_transfer {e r : ℝ} {m n : ℕ} (h : ArcWitness (angular (-e) 1) r)
    (hm : Odd m) (hn : 0 < n) (hlen : (m:ℝ)*(1+e) ≤ 2*n) (a : ZMod m) :
    r*m < capacity (induced (arc m n a)) := by
  exact IntervalWitness.transfer h hm hn hlen a

/-- The full circle gives the lifting capacity. Restricting the two
multipliers to powers of two gives a lower bound for any alphabet. -/
theorem projected_circle :
    projected (Set.univ : Set UnitAddCircle) = cT ∧
    ∀ E : Set UnitAddCircle, MeasurableSet E →
      0 ≤ dyadicProjected E ∧ dyadicProjected E ≤ projected E ∧ projected E ≤ volume.real E := by
  exact ⟨projected.full,fun E he => ⟨dyadic_nonneg _,dyadic_le_projected _,
    projected.le_measure (fun _ => nsmul_preserves) he⟩⟩

/-- Grouping copies is exact. In a mixed product one may charge one
factor at its volume and the other at its projected capacity. -/
theorem projected_products {d e : ℕ} {A : Set (Torus d)} {B : Set (Torus e)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∀ n, projected (boxPower n A) = projected A ^ n) ∧
    projected A * projected B ≤ projected (A ×ˢ B) ∧
    projected (A ×ˢ B) ≤ projected A * volume.real B ∧
    projected (A ×ˢ B) ≤ volume.real A * projected B := by
  have hd : Uniform (Torus d) := fun _ => stretch d
  have he : Uniform (Torus e) := fun _ => stretch e
  exact ⟨projected.power _,projected.prod_lower hd he _ _,
    projected.prod_upper' he hb _,projected.prod_upper hd ha _⟩

/-- Multiplicative upper prices for every measurable alphabet, exact at A.
Shared decisions are unconditional. Distinguishing preimages uses the
hypothesis on dyadic differences. -/
theorem torus_prices {split : Prop} {n : ℕ} {A : Set (Torus n)}
    (ok : split → rho = 1) (ha : MeasurableSet A) :
    ∃ W : ∀ n, Set (Torus n) → ℝ,
      W n A = projected A ∧
      (∀ d E, MeasurableSet E → projected E ≤ W d E ∧ W d E ≤ volume.real E) ∧
      (∀ d E F, MeasurableSet E → MeasurableSet F → E ⊆ F → W d E ≤ W d F) ∧
      (∀ d e E F, MeasurableSet E → MeasurableSet F →
        W (d+e) (joined E F) = W d E * W e F) ∧
      ∀ {m : ℕ} {ι : Type} [Fintype ι] {a b : ι → ℕ} {T : Set (Torus m)}, MeasurableSet T →
        ∀ {P : ∀ i, Set (Torus (a i))} {Q : ∀ i, Set (Torus (b i))},
          OrderedBlocks split T P Q →
            ∑ i, volume.real (P i) * W (b i) (Q i) ≤ W m T := OrderedBlocks.prices ok ha

/-- A product can be retained in every terminal branch. The same
inequality holds with a common measurable alphabet appended. -/
theorem torus_blocks {split : Prop} {n : ℕ} {A : Set (Torus n)}
    {ι : Type} [Fintype ι] {d e : ι → ℕ}
    {P : ∀ i, Set (Torus (d i))} {Q : ∀ i, Set (Torus (e i))}
    (ok : split → rho = 1) (ha : MeasurableSet A) (h : OrderedBlocks split A P Q) :
    (∑ i, volume.real (P i) * projected (Q i)) ≤ projected A ∧
    ∀ {k : ℕ} {D : Set (Torus k)}, MeasurableSet D →
      ∑ i, volume.real (P i) * projected (Q i ×ˢ D) ≤ projected (A ×ˢ D) := OrderedBlocks.capacities ok ha h

/-- Interval products, including the half interval and the two-letter cubic. -/
theorem projected_intervals :
    (∀ e : ℝ, 0 ≤ e → e ≤ 1/2 →
      1 ≤ 2*dyadicProjected (angular (-e) 1) ∧ 2*projected (angular (-e) 1) ≤ 1+e) ∧
    (∀ e : ℝ, 0 ≤ e → e ≤ 1/4 →
      1 + pooledGain e ≤ 2*projected (angular (-e) 1)) ∧
    (let u := 2*projected (angular (-0.18) 1)
     1.02466 < u ∧ 0.9508560913*u + 1.2718140366 ≤ (2+(u-1)/0.18)*u^2) := projected.intervals

/-- Simultaneous values at an arbitrary target, including the spare
preimage formula and the joint integral bound for separated arcs. -/
theorem common_arc_prices (A : Set UnitAddCircle) (ha : MeasurableSet A) :
    let prices := fun (C : Set UnitAddCircle → ℝ) (split : Prop) =>
      ∃ W : Set UnitAddCircle → ℝ,
        W A = C A ∧
        (∀ E, MeasurableSet E → C E ≤ W E ∧ W E ≤ volume.real E) ∧
        (∀ E F, MeasurableSet E → MeasurableSet F → E ⊆ F → W E ≤ W F) ∧
        (let g := fun f : ℝ => 2*W (angular (-f) 1)-1
         let η := sSup (insert (0:ℝ)
           ((fun f => (f-f^2/(4-6*f)-3*g f)/(1+g f)) '' Set.Ioc (0:ℝ) 0.193))
         ∃ c : ℝ, 0 ≤ c ∧ 0 ≤ η ∧ Monotone g ∧
          (∀ e : ℝ, 0 < e → e ≤ 1/2 → e*c ≤ g e) ∧
          (split → ∀ l e : ℝ, 0 ≤ l → 0 < e → 2*e ≤ 1-l/2 →
            1+e*c ≤ 2*W (separatedArcs l e)) ∧
          0.00274 ≤ (∫ t in (0:ℝ)..0.194, g t) ∧
          0.0038684 ≤ (∫ t in (0:ℝ)..0.194, g t) + 0.094^2*c ∧
          0.0038684 < (∫ t in (0:ℝ)..0.193, g t) + 0.089^2*c ∧
          (∀ l e : ℝ, 0 < e → 2*e ≤ l → 2*e ≤ 1-l/2 →
            let w := 2*W (separatedArcs l e)
            1+e*η ≤ w ∧ ∀ f : ℝ, 0 < f → f ≤ 0.4 →
              1+e*((f-f^2/(4-6*f)-3*g f)/(1+g f)) ≤ w) ∧
          0.0033615 < (∫ t in (0:ℝ)..0.193, g t) + 0.089^2 * η)
    prices projected (rho = 1) ∧ prices dyadicProjected False := by
  refine ⟨projected.common A ha _ ⟨rho = 1,true⟩ ?_,projected.common A ha _ joint
    (fun _ h => dyadic_cost h)⟩
  intro E hE
  exact ((Alphabet.Coordinates.circle hE).cost_eq (p := ⟨rho = 1,true⟩) rfl id).symm

/-- A finite sequence of readings transfers under the same dyadic
hypothesis as the block inequality. On odd grids the transfer is
unconditional. Shared choices allow every coprime modulus. -/
theorem reading_transfer {split : Prop} {d q : ℕ} {E : Set (Torus d)}
    (hd : 0 < d) (hq : 0 < q) (he : MeasurableSet E)
    (h : ReadsTo split E (fun x y _ => q • x = q • y)) :
    ((split → rho = 1) → volume.real E ^ (d⁻¹ : ℝ) ≤ cT) ∧
    (¬split → ∀ F : Finset (Torus d), ↑F ⊆ E → F.Nonempty →
      ∃ y ∈ F, ∀ x ∈ F, ∀ z ∈ F, x+z=y+y → q • x = q • y) ∧
    ∀ (m : ℕ) [NeZero m], q.Coprime m → (split → Odd m) →
      (∀ t, Reducible (grid (m := m) t ⁻¹' E)) ∧
      volume.real E ^ (d⁻¹ : ℝ) ≤ capacity (P m) / m := by
  let _ : Policy := ⟨split,false⟩
  have hs : Captures q E := ReadsTo.tested h
  refine ⟨fun ok => ?_,fun no F hF hn => ?_,fun m _ hc hm => ?_⟩
  · have ht := projected.captured (A := boxPower d (Set.univ : Set UnitAddCircle))
      one_pos hq he (fun _ _ => mem_boxPower.mpr fun _ => Set.mem_univ _) hs ok
    rw [projected.power,projected.full] at ht
    apply le_of_pow_le_pow_left₀ hd.ne' cT_pos.le
    rwa [Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne']
  · obtain ⟨y,hy,hy'⟩ := (Tested.plain hs no).expose id F hn
    exact ⟨y,hy,fun x hx z hz e => hy' x hx z hz ⟨hF hx,hF hy,hF hz,e⟩⟩
  · have hr := hs.coprime_grid hc hm
    refine ⟨hr,?_⟩
    by_cases yes : split
    · exact transfer_from_grids (hm yes) hd he hr
    exact Separates.transfer (Tested.plain hs yes) hc hd hq he

/-- General dyadic transfer for sequential measurable readings. -/
theorem dyadic_transfer {d B : ℕ} {E : Set (Torus d)} (hd : 0 < d) (he : MeasurableSet E)
    (f : Fin d → Torus d → ℝ) (hf : ∀ i, Measurable (f i))
    (h : ∀ i, ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, x+z=y+y →
      (∀ j < i, x j = y j ∧ y j = z j) →
      2*f i y ≤ f i x + f i z ∧ (f i x = f i y → (2^B : ℕ) • x i = (2^B : ℕ) • y i)) :
    rho^B * volume.real E ^ (d⁻¹ : ℝ) ≤ cT := by
  apply DyadicRule.reduction _ hd he
  exact DyadicRule.of_readings f hf fun i _ _ _ e =>
    h i _ e.1 _ e.2.1 _ e.2.2.1 e.2.2.2

/-- The stronger torus bound is conditional on the joint dyadic supremum. -/
theorem dyadic_conditional (h : rho = 1) : 0.584400 < cT ∧ IntegerRate 0.584400 := by
  have a := split_rate.trans_le (Alphabet.full_torus (p := separate) fun _ => h)
  exact ⟨a,integer_rate a.le⟩

/-- Explicit Behrend exponents, unconditionally and under the dyadic hypothesis. -/
theorem behrend_sets :
    let bound := fun C : ℝ => limsup loss atTop < C ∧ ∀ᶠ N : ℕ in atTop,
      ∃ S ⊆ Finset.range N, ThreeAPFree (S : Set ℕ) ∧
        (N:ℝ) < S.card * (2:ℝ) ^ (C * Real.sqrt (Real.logb 2 N))
    bound 2.495091 ∧ (rho = 1 → bound 2.489935) := by
  constructor
  · apply integer_sets (by norm_num) torus_rate
    exact coefficient_lt (by norm_num) (by norm_num) (by
      norm_num [Finset.sum_range_succ,Nat.factorial])
  intro h
  apply integer_sets (by norm_num) (dyadic_conditional h).1
  exact coefficient_lt (by norm_num) (by norm_num) (by
    norm_num [Finset.sum_range_succ,Nat.factorial])

/-- The dyadic obstruction holds at every fixed exponent. -/
theorem fixed_powers :
    rhoAt 1 = 1/2 ∧ 3/4 ≤ rhoAt 2 ∧
    (∀ k, 0 < k → rhoAt k < 1) ∧
    (∀ k l, 0 < k → k ≤ l → rhoAt k ≤ rhoAt l) ∧
    Tendsto rhoAt atTop (𝓝 rho) ∧ rho ≤ 1 :=
  ⟨rhoAt_one,rhoAt_two,fun _ => rhoAt_lt_one,fun _ _ => rhoAt_mono,tendsto_rhoAt,rho_le_one⟩

/-- A finite-dimensional layer modulo four. -/
theorem mod_four_layer (n : ℕ) :
    ∃ S : Finset (Digits 2 n), EvenSteps S ∧ (3/4:ℝ)^n / (n+1) ≤ proportion S :=
  even_layer n

/-- Sampling a torus set on a grid whose order is coprime to the dilation. -/
theorem dilated_transfer {d q m : ℕ} [NeZero m] {E : Set (Torus d)} (hd : 0 < d)
    (hE : MeasurableSet E) (h : Lifts q E) (hc : q.Coprime m) :
    volume.real E ^ (d⁻¹ : ℝ) ≤ capacity (P m) / m :=
  h.transfer hc hd hE

/-- For a lifting set, ordinary removal reduces to removal within
the fibres of its dilation. -/
theorem lifting_removal {d q : ℕ} {E : Set (Torus d)} (h : Lifts q E) :
    (∀ F : Finset (Torus d), ↑F ⊆ E → F.Nonempty →
      ∃ y ∈ F, ∀ x ∈ F, ∀ z ∈ F, x+z=y+y → q • x = q • y) ∧
    (Reducible E ↔ ∀ t, Reducible {x ∈ E | q • x = t}) ∧
    (∀ A ⊆ E, q ∣ 2 ∨ A.InjOn (fun x => q • x) → Reducible A) := by
  exact ⟨h.potential.remove,h.potential.reducible_iff,fun _ ha => h.reducible ha⟩

/-- A half bound for every lifting set, and the obstruction at odd dilation. -/
theorem lifting_measure {d q : ℕ} {E : Set (Torus d)} (hd : 0 < d) (hq : 0 < q)
    (hE : MeasurableSet E) (h : Lifts q E) :
    volume.real E ≤ 1/2 ∧ (Odd q → volume.real E ≤ (1/2)^d) := by
  exact ⟨h.half hd hq hE,fun hu => h.odd_measure hu hE⟩

/-- Reducible sets and lifting sets at coprime moduli permit removal
on every translate of the grid. -/
theorem grid_removal {m d : ℕ} [NeZero m] {E : Set (Torus d)}
    (h : Reducible E ∨ ∃ q, Lifts q E ∧ q.Coprime m) :
    ∀ t, Reducible (grid (m := m) t ⁻¹' E) := by
  rcases h with h|⟨q,h,hq⟩
  · exact h.preimage_grid
  · exact h.on_grid hq

/-- A single sampled list supplies explicit finite sets at every product length. -/
theorem ordered_grid_transfer {m d : ℕ} [NeZero m] {E : Set (Torus d)}
    (hm : Odd m) (hE : MeasurableSet E) (h : ∀ t, Reducible (grid (m := m) t ⁻¹' E)) :
    ∃ k : ℕ, (m:ℝ)^d * volume.real E ≤ k ∧ OrderedList m d k ∧
      ∀ n : ℕ, ∃ S : Set (Fin (n*d) → ZMod m), S.Finite ∧ ThreeAPFree S ∧
        k^n ≤ (n+1)^k * S.ncard := grid_codes hm hE h

/-- Slicing before sampling gives a linear loss in the dimension. -/
theorem finite_grid_transfer {m d q : ℕ} [NeZero m] {E : Set (Torus d)}
    (hc : q.Coprime m) (he : MeasurableSet E) (h : Lifts q E) (n : ℕ) :
    ∃ S : Set (Fin (n*d) → ZMod m), S.Finite ∧ ThreeAPFree S ∧
      ((m:ℝ)^d * volume.real E)^n ≤ (1 + (n:ℝ)*d*m^2) * S.ncard := h.grid_size hc he n

/-- The grid comparison for reducible sets and the dimension-independent half bound. -/
theorem reducible_bounds {d : ℕ} (hd : 0 < d) {E : Set (Torus d)}
    (hE : MeasurableSet E) (h : Reducible E) :
    (∀ m : ℕ, Odd m → volume.real E ^ (d⁻¹ : ℝ) ≤ capacity (P m) / m) ∧
    volume.real E ^ (d⁻¹ : ℝ) ≤ liminf normalized throughPrimes ∧
    volume.real E ^ (d⁻¹ : ℝ) ≤ Jinf ∧ volume.real E ≤ 1/2 := by
  refine ⟨?_,h.liminf hd hE,h.upper hd hE,h.half hd hE⟩
  intro m hm
  have : NeZero m := ⟨by obtain ⟨k,hk⟩ := hm; omega⟩
  exact h.transfer hm hd hE

/-- Positive measure gives every sufficiently small step, and in
positive dimension it gives a progression with distinct endpoints. -/
theorem local_progressions {d : ℕ} (hd : 0 < d) {E : Set (Torus d)}
    (hE : MeasurableSet E) (hv : volume E ≠ 0) :
    (∀ᶠ h in 𝓝 (0 : Torus d), ∃ x ∈ E, h+x ∈ E ∧ -h+x ∈ E) ∧
    ∃ x ∈ E, ∃ y ∈ E, ∃ z ∈ E, x+z=y+y ∧ x≠z := by
  refine ⟨small_steps hE hv,?_⟩
  by_contra h
  exact hv (distinct_free_null hd hE fun x hx y hy z hz e =>
    by_contra fun hn => h ⟨x,hx,y,hy,z,hz,e,hn⟩)

/-- Every measurable progression-free set on a positive-dimensional torus is null. -/
theorem null_progression_free {d : ℕ} (hd : 0 < d) {E : Set (Torus d)}
    (hE : MeasurableSet E) (h : ThreeAPFree E) : volume E = 0 :=
  ap_free_null hd hE h

/-- The prime bound and its limiting form. -/
theorem prime_upper_bounds :
    (∀ p : ℕ, p.Prime → capacity (P p) / p ≤ J p) ∧
    Tendsto J atTop (𝓝 Jinf) ∧
    cT ≤ liminf normalized throughPrimes ∧
    liminf normalized throughPrimes ≤ limsup normalized throughPrimes ∧
    limsup normalized throughPrimes ≤ Jinf ∧
    0.8414343723 ≤ Jinf ∧ Jinf < 0.8414343724 := by
  refine ⟨?_,J_tendsto,torus_le_liminf,prime_limits.1,prime_limits.2,Jinf_estimate⟩
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  exact prime_upper p

/-- The generating function version of the prime constant. -/
theorem prime_formula (p : ℕ) (hp : 1 < p) :
    J p = ⨅ s : Set.Ioo (0 : ℝ) 1,
      (1 - (s.val ^ p)) / (p * (1 - s.val) * s.val ^ (((p : ℝ) - 1) / 3)) :=
  J_formula hp

/-- One common system of block values works for all finite ordered quotients
and for averages of torus sections ordered separately on almost every grid. -/
theorem block_upper_bounds (p d : ℕ) [Fact p.Prime] :
    ∃ v : Set (Fin d → ZMod p) → ℝ,
      Monotone v ∧ v ∅ = 0 ∧ v Set.univ = capacity (P p)^d ∧
      (∀ S a, v ((a + ·) '' S) = v S) ∧
      (∀ S, capacity (induced S) ≤ v S ∧ v S ≤ S.ncard) ∧
      (∀ (ι : Type) [Fintype ι] (B : ι → Set (Fin d → ZMod p)) (r : ι → ℕ),
        (∀ i j k, ∀ x ∈ B i, ∀ y ∈ B j, ∀ z ∈ B k, x+z=y+y →
          r i < r j ∨ r k < r j ∨ (i = j ∧ j = k)) →
        (∑ i, v (B i)) / (p : ℝ)^d ≤ (capacity (P p) / p)^d) ∧
      (∀ (ι : Type) [Fintype ι] (E : ι → Set (Torus d)), (∀ i, MeasurableSet (E i)) →
        (∀ᵐ t : Torus d ∂volume, ∃ r : ι → ℕ, ∀ i j k,
          ∀ x ∈ grid (m := p) t ⁻¹' E i, ∀ y ∈ grid t ⁻¹' E j, ∀ z ∈ grid t ⁻¹' E k,
            x+z=y+y → r i < r j ∨ r k < r j ∨ (i = j ∧ j = k)) →
        (∫ t : Torus d, (∑ i, v (grid (m := p) t ⁻¹' E i)) / (p : ℝ)^d) ≤
          (capacity (P p) / p)^d) ∧
      (capacity (P p) / p)^d ≤ J p ^ d := by
  obtain ⟨V,hV⟩ := Valuation.exists_at (cyclic p)
  change V.val (cyclic p) = capacity (P p) at hV
  have hv : V.Vset (Set.univ : Set (Fin d → ZMod p)) = capacity (P p)^d := by
    rw [Valuation.Vset,← hV,← V.vec]
    exact V.eq (f := fun x => x.val) (g := fun x => ⟨x,Set.mem_univ _⟩)
      (fun _ _ _ e => funext e) (fun _ _ _ e => congrFun e)
  refine ⟨V.Vset,fun _ _ h => V.set_mono h,V.set_empty,hv,V.set_translate,
    fun S => ⟨(V.bounds (restrict S)).1,V.set_le_card S⟩,
    fun _ _ B r h => (quotient_upper V hV B r h).1,
    fun _ _ E he h => quotient_average V hV E he h,?_⟩
  have := one_le_capacity (P_diag p)
  exact pow_le_pow_left₀ (by positivity) (prime_upper p) d

end Shannon
