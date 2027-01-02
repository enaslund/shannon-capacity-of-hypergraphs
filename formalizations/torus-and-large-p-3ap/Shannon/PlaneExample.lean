module

public import Shannon.Lists

@[expose] public section

/-!
# The plane at modulus 101

A rational shape with a translated grid gives 3113 points. All
membership tests are integral in units of 1/20200.
-/

namespace Shannon.GridExample
open Shape Finset

abbrev DigitPair := Fin 101 × Fin 101
def word (x : DigitPair) : Fin 2 → ZMod 101 := ![x.1, x.2]

lemma word_inj : Function.Injective word :=
  fun _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)

def inside {X : Type} [Ring X] [LinearOrder X] (t r : X) : Prop :=
  let h := 18180 - 21*(t-1010)
  let s := 20*r+9*t
  let z := s+h-9090
  let l := max 0 (h-9090)
  let u := min (2*h) (20200+l)
  (0 < t ∧ t < 1010 ∧ 0 < s ∧ s < 20200 ∧ s < 2020 + 21*t) ∨
    (1010 < t ∧ 0 < h ∧ ((l < z ∧ 2*z < u) ∨
      (20200 < z ∧ 2*z < 40400+u ∧ z < 32320)))

def hit (x : DigitPair) := inside (20*(x.1.val : ℤ)+1) (20*(x.2.val : ℤ)-947)

instance (x : DigitPair) : Decidable (hit x) := by unfold hit inside; infer_instance

def dots := (univ.filter hit).image word

private lemma tabulate (f : Fin 101 → ℕ) :
    ∑ i, f i = ((List.finRange 101).map f).sum := by
  rw [← List.sum_toFinset f (List.nodup_finRange _), List.toFinset_finRange]

set_option maxHeartbeats 1600000 in
lemma number : dots.card = 3113 := by
  rw [dots, card_image_of_injective _ word_inj, card_filter, Fintype.sum_prod_type]
  simp only [tabulate]
  decide +kernel

noncomputable section

def p : Shape where
  a := 9/10
  b := 21/20
  L := 1/10
  ha := by norm_num
  ha' := by norm_num
  hb := by norm_num
  hL := by norm_num
  hL' := by norm_num

lemma member {t r : ℝ} (h : inside t r) :
    (angle (p.A+t/1010),angle (r/1010-p.a*p.A/2)) ∈ p.region p.top := by
  let q := p.A+t/1010
  let s := (20*r+9*t)/20200
  let z := (20*r+9*t+18180-21*(t-1010)-9090)/10100
  have e (v : ℝ) : p.point ⟨q,s,v⟩ =
      (angle (p.A+t/1010),angle (r/1010-p.a*p.A/2)) := by
    unfold q s point
    dsimp only [p]
    congr 2
    ring
  unfold inside at h
  dsimp only at h
  rcases h with ⟨a,b,c,d,f⟩|⟨a,b,h⟩
  · refine ⟨_, .inl ?_, e s⟩
    norm_num [Low,q,p,start,A,top,s,width,Set.mem_Ioo]
    repeat' first | constructor | linarith
  have f : q ∈ Set.Ioo (p.A+1) (min p.top p.top) := by
    norm_num [q,p,A,top]
    constructor <;> linarith
  have el : p.ell (p.ht q) = max 0 (18180-21*(t-1010)-9090) / 10100 := by
    rw [ell,← max_div_div_right (by norm_num), zero_div]
    congr 1
    unfold ht q A
    dsimp only [p]
    ring
  rcases h with ⟨c,d⟩|⟨c,d,g⟩
  · have c' := (max_lt_iff.mp c).1
    refine ⟨_,.inr ⟨f, ?_, ?_, .inl ⟨?_,?_⟩⟩,e z⟩ <;>
      simp only [Shape.U,el,lt_min_iff] at * <;>
      norm_num [s,z,q,p,A,ht] <;>
      repeat' first | constructor | linarith
  · rw [← sub_lt_iff_lt_add'] at d
    refine ⟨_,.inr ⟨f, ?_, ?_, .inr ⟨?_,?_⟩⟩,e (z-2)⟩ <;>
      simp only [Shape.U,el,lt_min_iff] at * <;>
      norm_num [s,z,q,p,A,ht,M] <;>
      repeat' first | constructor | linarith

def shift : Torus 2 := ![angle (p.A+1/1010),angle (-947/1010-p.a*p.A/2)]

lemma on_grid (x) (h : hit x) : pairMap (grid shift (word x)) ∈ p.region p.top := by
  have h' : inside (20*(x.1.val : ℝ)+1) (20*(x.2.val : ℝ)-947) := by
    unfold hit inside at h
    unfold inside
    dsimp only at h ⊢
    exact_mod_cast h
  convert member h' using 1
  change (ZMod.toAddCircle (N := 101) x.1 + angle (p.A+1/1010),
    ZMod.toAddCircle (N := 101) x.2 + angle (-947/1010-p.a*p.A/2)) = _
  have a (j : Fin 101) : ZMod.toAddCircle (N := 101) j = angle (2*j.val/101) := by
    erw [ZMod.toAddCircle_apply (N := 101) j,angle_apply]
    congr 1
    change (j.val : ℝ) / (101:ℕ) = _
    push_cast
    ring
  erw [a x.1, a x.2, ← map_add, ← map_add]
  congr 2 <;> ring

lemma reducible (S : Finset (Fin 2 → ZMod 101))
    (hs : ∀ w ∈ S, pairMap (grid shift w) ∈ p.region p.top) :
    Reducible (S : Set (Fin 2 → ZMod 101)) := by
  intro F hF hn
  have : Nonempty F := hn.to_subtype
  obtain ⟨j,hj⟩ := p.remove p.top (fun i : F => pairMap (grid shift i.val)) (by
    exact fun i => hs i.val (hF i.property))
  refine ⟨j,j.property,fun x hx z hz e => grid_injective shift (pair_inj ?_)⟩
  apply hj ⟨x,hx⟩ ⟨z,hz⟩
  rw [← map_add,← map_add]
  exact congrArg pairMap (grid_ap shift e)

lemma ordered_hits (S : Finset DigitPair) (hs : ∀ x ∈ S, hit x)
    (n : ℕ) (hn : n ≤ (S.image word).card) : OrderedList 101 2 n := by
  apply Reducible.toList (by decide) (reducible (S.image word) ?_) hn
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  exact on_grid x (hs x hx)

lemma good_filter (S : Finset DigitPair) : ∀ x ∈ S.filter hit, hit x :=
  fun _ h => (mem_filter.mp h).2

theorem plane_101 {n : ℕ} (hn : n ≤ 3113) : OrderedList 101 2 n :=
  ordered_hits _ (good_filter univ) n (hn.trans number.ge)

end
end Shannon.GridExample
