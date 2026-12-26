module

public import Shannon.Ledger
public import Shannon.Sweep
public import Std.Data.TreeMap.Lemmas

@[expose] public section

/-!
# Exact accumulation of sparse rows

A tree indexed by integer frequencies holds the two profile coefficients.
The scalar coefficients are separate. Each update adds the value of a
single term, so collisions and repeated keys are allowed in every row.
-/

namespace Shannon.Ledger

open Sweep Std

abbrev Map := TreeMap ℕ (ℚ × ℚ)

def D : ℕ := 10^12
def K : ℕ := 10^60

def toInput (v : ℕ × ℚ × ℚ) : Input := ⟨v.1,v.2.1,v.2.2⟩

def inputs (m : Map) := m.toList.map toInput

noncomputable def mapValue (h x : ℝ → ℝ) (m : Map) :=
  ((inputs m).map (Input.value D h x)).sum

private lemma insert_value {m : Map} (k : ℕ) (a b : ℚ) (f : ℕ × ℚ × ℚ → ℝ) :
    ((m.insert k (a,b)).toList.map f).sum =
      f (k,a,b) + ((m.toList.filter fun u ↦ decide (¬k == u.1)).map f).sum := by
  rw [(TreeMap.toList_insert_perm.map f).sum_eq]
  rfl

private lemma replace_value (m : Map) (k : ℕ) (v : ℚ × ℚ)
    (f : ℕ × ℚ × ℚ → ℝ) (zero : f (k,0,0) = 0) :
    ((m.insert k v).toList.map f).sum =
      (m.toList.map f).sum + (f (k,v) - f (k,m.getD k (0,0))) := by
  rw [TreeMap.getD_eq_getD_getElem?]
  rcases v with ⟨a,b⟩
  rw [insert_value]
  cases h : m[k]? with
  | none =>
    have hf : (m.toList.filter fun u ↦ decide (¬k == u.1)) = m.toList := by
      apply List.filter_eq_self.mpr
      rintro ⟨j,z⟩ hj
      simp only [decide_eq_true_eq,beq_iff_eq]
      rintro rfl
      rw [TreeMap.mem_toList_iff_getElem?_eq_some,h] at hj
      contradiction
    rw [hf]; simp [zero,add_comm]
  | some v =>
    rcases v with ⟨c,d⟩
    have he : (m.insert k (c,d)).toList = m.toList := by
      apply TreeMap.Equiv.toList_eq
      apply TreeMap.Equiv.of_forall_constGet?_eq
      intro j
      by_cases heq : k = j
      · subst j
        simp [h]
      · simp [TreeMap.getElem?_insert,heq]
    have hv := insert_value (m := m) k c d f
    rw [he] at hv
    dsimp only [Option.getD]
    linarith only [hv]

def bump (m : Map) (k : ℕ) (c : ℚ) : Map :=
  let i := (k-10)/2
  let old := m.getD i (0,0)
  if k % 2 = 0 then m.insert i (old.1+c,old.2) else m.insert i (old.1,old.2+c)

lemma bump_value (h x : ℝ → ℝ) (m : Map) (k : ℕ) (c : ℚ) :
    mapValue h x (bump m k c) = mapValue h x m +
      (c:ℝ) * (if k % 2 = 0 then h ((((k-10)/2 : ℕ):ℝ) / 10^12)
        else x ((((k-10)/2 : ℕ):ℝ) / 10^12)) := by
  let f := Input.value D h x ∘ toInput
  have hz : f ((k-10)/2,0,0) = 0 := by simp [f,Input.value,toInput]
  simp only [mapValue,inputs,List.map_map,bump]
  split <;> rw [replace_value _ _ _ f hz] <;>
    simp only [f,Function.comp_apply,Input.value,toInput,D,Rat.cast_add,Nat.cast_pow,
      Nat.cast_ofNat] <;> ring

structure State where
  c : ℚ := 0
  target : ℚ := 0
  u : ℚ := 0
  m : ℚ := 0
  z : ℚ := 0
  plus : ℚ := 0
  minus : ℚ := 0
  profile : Map := ∅

def update (s : State) (term : ℕ × ℚ) : State :=
  let c := term.2
  match term.1 with
  | 0 => {s with c := s.c+c}
  | 1 => {s with target := s.target+c}
  | 2 => {s with u := s.u+c}
  | 3 => {s with m := s.m+c}
  | 4 => {s with z := s.z+c}
  | 5 => {s with plus := s.plus+c}
  | 6 => {s with minus := s.minus+c}
  | k => {s with profile := bump s.profile k c}

def accumulate (s : State) (es : List Expr) : State :=
  es.foldl (fun acc e ↦ e.foldl update acc) s

def summarize (es : List Expr) : State := accumulate {} es

section Sound
variable (h x : ℝ → ℝ) (T U M Z plus minus : ℝ)

noncomputable def eval (s : State) : ℝ :=
  s.c + mapValue h x s.profile + s.u * U + s.m * M + s.z * Z +
    s.plus * plus + s.minus * minus + s.target * T

theorem update_eval (s : State) (term : ℕ × ℚ) :
    eval h x T U M Z plus minus (update s term) =
    eval h x T U M Z plus minus s +
      (term.2:ℝ) * prices h x T U M Z plus minus term.1 := by
  rcases term with ⟨k,c⟩
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [eval, update, prices, Rat.cast_add,bump_value] <;> ring

theorem row_eval (s : State) (e : Expr) :
    eval h x T U M Z plus minus (e.foldl update s) = eval h x T U M Z plus minus s +
      value (prices h x T U M Z plus minus) e := by
  induction e generalizing s with
  | nil => simp [value]
  | cons t e ih =>
    rw [List.foldl_cons,ih,update_eval]
    simp only [value,List.map_cons,List.sum_cons,add_assoc]

theorem accumulate_eval (s : State) (es : List Expr) :
    eval h x T U M Z plus minus (accumulate s es) = eval h x T U M Z plus minus s +
      total (prices h x T U M Z plus minus) es := by
  induction es generalizing s with
  | nil => simp [accumulate,total]
  | cons e es ih =>
    change eval _ _ _ _ _ _ _ _ (accumulate (e.foldl update s) es) = _
    rw [ih,row_eval]
    simp only [total,List.map_cons,List.sum_cons,add_assoc]

theorem summary_eq (es : List Expr) :
    eval h x T U M Z plus minus (summarize es) = total (prices h x T U M Z plus minus) es := by
  rw [summarize,accumulate_eval]
  have h0 : (∅ : Map).toList = [] := by rfl
  simp [eval,mapValue,inputs,h0]

end Sound

end Shannon.Ledger
