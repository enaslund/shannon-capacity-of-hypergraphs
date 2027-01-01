module

public import F11.Certificate
public import F11.Growth
public import F11.Parameters
public import F11.Physical

/-! The normalized state values and the four parameter values satisfy all the rules. -/

@[expose] public section
noncomputable section
namespace Shannon.F11.Flow

lemma positive (i : ℕ) : 0 < reference i := by
  have h : ∀ z ∈ numerators, 0 < z := by decide +kernel
  rw [reference,List.getD_eq_getElem?_getD]
  by_cases hi : i < numerators.length
  · rw [List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (le_of_not_gt hi)]
    exact unit_pos

def q := (reference 51 : ℝ) / U

lemma decimal : 6.721941038178462830506515669704 = q := by
  have h : reference 51 = 67219410381784628305065156697040000000000 := by decide +kernel
  norm_num [q,h,U]

def extend (a b d r : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  if i < 47 then x i else
  if i = 47 then a else
  if i = 48 then b else
  if i = 49 then d else
  if i = 50 then r else (reference i : ℝ) / U

lemma parameters {a b d r : ℝ} (h : Laws a b d r) (x y : ℕ → ℝ) :
    ∀ t ∈ [aa,ab,ad,br], Fits (extend a b d r x) (extend a b d r y) t := by
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [Fits,aa,mon,extend]
    linear_combination h.aa
  · norm_num [Fits,ab,mon,extend]
    linear_combination h.ab
  · norm_num [Fits,ad,mon,extend]
    linear_combination h.ad
  · norm_num [Fits,br,mon,extend]
    linear_combination h.br

variable (V : Prices) (r : ℝ)

def assign := extend (price V A) (price V B) (price V D) r

lemma states (h : capacity P11 ≤ q) (n i : ℕ) (hi : i < 47) :
    Fits (assign V r (relative V n)) (assign V r (relative V (n+1))) (physical i) := by
  have e (b : Block) (hb : b ∈ Data.row i) :
      ((edge i b).mult : ℝ) * mon (assign V r (relative V n)) (edge i b).vars =
      fee V q b * relative V n b.dest := by
    have hj := (next_state hi hb).1
    unfold fee
    cases he : b.kind <;> simp [edge,he,entries,mon,assign,extend,hj,factor,q]
  simp only [Fits,physical,List.map_map,Function.comp_def]
  rw [List.map_congr_left e]
  refine (advance V h n i hi).trans (le_of_eq ?_)
  simp [mon,assign,extend,hi,q]
  ring

theorem capacity_gt_q : q < capacity P11 := by
  by_contra! h
  obtain ⟨V⟩ := Tensor.global_exists target
  obtain ⟨r,hr⟩ := parameter_laws V
  refine verified.impossible positive (fun n => assign V r (relative V n))
    (assign V r (fun _ => 1)) ?_ ?_ ?_ ?_
  · intro n i
    unfold assign extend
    split_ifs with hi
    · exact relative_pos V n i hi
    · exact hr.pa
    · exact hr.pb
    · exact hr.pd
    · exact hr.pr
    · exact div_pos (Nat.cast_pos.mpr (positive i)) (Nat.cast_pos.mpr unit_pos)
  · intro n i
    unfold assign extend
    split
    · exact relative_le V n i
    · exact le_rfl
  · intro n i hi
    unfold assign extend
    split_ifs <;> first | omega | rfl
  · intro n t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      exact states V r h n i (List.mem_range.mp hi)
    · exact parameters hr _ _ t ht

end Shannon.F11.Flow
