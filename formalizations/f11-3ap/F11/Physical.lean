module

public import F11.BlockPrices
public import F11.RowTests
public import F11.Closure

/-!
# Recursion on physical words

At depth n we have words of length 3n+2. The guards on depth n
give both the order at the next step and the guards at depth n+1.
-/

@[expose] public section
noncomputable section
namespace Shannon.F11
open Data Block

def wordsAt : ℕ → ℕ → Language
  | 0, i => {last i}
  | n+1, i => cover (words (wordsAt n)) (row i)

lemma uniform (n : ℕ) : ∀ i, ∀ w ∈ wordsAt n i, w.length = 3*n+2 := by
  induction n with
  | zero => intro i w h; simp [wordsAt] at h; subst w; rfl
  | succ n ih =>
    intro i w h
    obtain ⟨b,_,hb⟩ := (mem_cover _).mp h
    rw [Block.length ih hb]
    omega

private lemma good_first (n : ℕ) : GoodFirst (wordsAt n) := by
  induction n with
  | zero =>
    intro w h
    simp only [wordsAt,Finset.mem_singleton] at h
    exact ⟨1,by decide,[0],h⟩
  | succ n ih =>
    intro w h
    obtain ⟨b,hb,hw⟩ := (mem_cover _).mp h
    obtain ⟨p,hp,v,he,_⟩ := Block.view ih hw
    have ht := (row_info (i := 17) (by decide)).2.1 _ hb
    simp only [regular,BEq.rfl,ite_true,Bool.and_eq_true,List.all_eq_true,
      List.contains_iff_mem] at ht
    exact ⟨_,ht.2 p hp,_,he⟩

private lemma follow {S : Family} {i j : ℕ} {p : Point} {v : Word}
    (h : path i p j = true) (hv : Reads S j v) : sweep S i (p.write v) := by
  simp only [path,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨a,ha,⟨ax,ac⟩,b,hb,⟨by',bc⟩,c,hc,cz,cj⟩ := h
  refine ⟨a,ha,p.y :: p.z :: v,⟨p.y :: p.z :: v,?_,by rw [ac,scale_one]⟩,?_⟩
  · refine ⟨b,hb,p.z :: v,⟨p.z :: v,?_,by rw [bc,scale_one]⟩,?_⟩
    · exact ⟨c,hc,v,cj.symm ▸ hv,by rw [cz,ZMod.natCast_zmod_val]⟩
    · rw [by',ZMod.natCast_zmod_val]
  · rw [ax,ZMod.natCast_zmod_val]; rfl

private lemma in_sweep (n i : ℕ) (hi : i < 47) (ne : i ≠ 17) :
    ∀ w ∈ wordsAt (n+1) i, sweep (ofSets (wordsAt n)) i w := by
  intro w h
  obtain ⟨b,hb,hw⟩ := (mem_cover _).mp h
  have hr := (row_info hi).2.1 _ hb
  simp only [regular,beq_iff_eq,ne,ite_false,Bool.and_eq_true] at hr
  cases b with
  | short => exact (Bool.false_ne_true hr.2).elim
  | full a p j =>
    obtain ⟨d,hd,u,hu,rfl⟩ := Finset.mem_image₂.mp hw
    have ht := List.all_eq_true.mp hr.2 _ (List.mem_map.mpr ⟨d,List.mem_toFinset.mp hd,rfl⟩)
    exact follow ht ⟨u,hu,rfl⟩

theorem guards (n : ℕ) : Holds guards0 (ofSets (wordsAt n)) := by
  induction n with
  | zero =>
    have e : ofSets (wordsAt 0) = fun i w => w = last i := by
      funext i w
      simp [ofSets,wordsAt]
    rw [e]
    exact holds_last
  | succ n ih => exact holds_next ih (in_sweep n)

lemma next_state {i : ℕ} (hi : i < 47) {e : Block} (he : e ∈ row i) :
    e.dest < 47 ∧ coeff e.tag ≠ 0 := by
  have h := (row_info hi).2.1 _ he
  simpa only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] using
    (Bool.and_eq_true_iff.mp h).1

variable (V : Prices)

def count (n i : ℕ) := size V (wordsAt n i)

lemma recursion (n i : ℕ) (hi : i < 47) :
    ((row i).map fun e => fee V (capacity P11) e * count V n e.dest).sum ≤ count V (n+1) i :=
  (List.sum_le_sum (fun _ he => block_value V (uniform n) (next_state hi he).2)).trans
    (ordered_sum V _ ((row_info hi).2.2.safe (guards n) (good_first n)))

lemma count_pos (n i : ℕ) (hi : i < 47) : 0 < count V n i := by
  induction n generalizing i with
  | zero => simp [count,size,wordsAt]
  | succ n ih =>
    refine lt_of_lt_of_le ?_ (recursion V n i hi)
    rcases h : row i with _ | ⟨b,r⟩
    · exact ((row_info hi).1 h).elim
    have pos (e : Block) (he : e ∈ b :: r) : 0 < fee V (capacity P11) e * count V n e.dest :=
      mul_pos (fee_pos V capacity_pos _) (ih _ (next_state hi (h.symm ▸ he)).1)
    rw [List.map_cons,List.sum_cons]
    refine add_pos_of_pos_of_nonneg (pos _ List.mem_cons_self) (List.sum_nonneg ?_)
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact (pos e (List.mem_cons_of_mem _ he)).le

/-- The value relative to the entire space, so every coordinate is at most 1. -/
def relative (n i : ℕ) := count V n i / capacity P11 ^ (3*n+2)

lemma relative_pos (n i : ℕ) (hi : i < 47) : 0 < relative V n i :=
  div_pos (count_pos V n i hi) (pow_pos capacity_pos _)

lemma relative_le (n i : ℕ) : relative V n i ≤ 1 :=
  (div_le_one (pow_pos capacity_pos _)).mpr (size_le V (uniform n i))

/-- A short edge pays for two coordinates. Its coefficient after
normalization is 1/q², even when q is only an upper bound on capacity. -/
theorem advance {q : ℝ} (h : capacity P11 ≤ q) (n i : ℕ) (hi : i < 47) :
    ((row i).map fun e => fee V q e * relative V n e.dest).sum ≤
      q^3 * relative V (n+1) i := by
  have hp := capacity_pos
  have hq := hp.trans_le h
  have fee_le (e : Block) : fee V q e * capacity P11 ^ 3 ≤ q^3 * fee V (capacity P11) e := by
    by_cases he : e.kind = .short
    · simp only [fee,he,factor]
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h 2)
        (mul_pos hq hp).le]
    have hf : fee V q e = fee V (capacity P11) e := by
      unfold fee
      cases h' : e.kind <;> first | rfl | exact (he h').elim
    rw [hf,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le h 3) (fee_pos V hp e).le
  rw [relative,← mul_div_assoc,le_div_iff₀ (by positivity),
    ← List.sum_map_mul_right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (recursion V n i hi) (by positivity))
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum (fun e _ => ?_)
  rw [relative,show 3*(n+1)+2 = 3*n+2+3 by omega,pow_add (capacity P11) (3*n+2) 3]
  apply le_trans (b := fee V q e * capacity P11 ^ 3 * count V n e.dest)
  · exact le_of_eq (by field_simp)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fee_le e) (value_nonneg _ _ _)

end Shannon.F11
