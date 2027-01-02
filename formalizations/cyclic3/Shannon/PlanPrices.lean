module

public import Shannon.Plans

/-!
# The two equal-price signed branches

A marker with a 1 at the current split is attached to the *whole*
zero child. Its contribution gets the left binary coefficient but the
weight of a 1 at this position.
-/

@[expose] public section
noncomputable section
namespace Shannon.Marker

variable {V : Valuation} {w : Inputs} {a b v : ℝ} {s : List ℕ} {xs ys zs : Area} {i : ℕ}

def value (r : ℝ) : Option ℕ → ℝ
  | none => 0
  | some k => r^k

lemma extra_has (hw : Valid V w) (ha : 0 ≤ a) (s : List ℕ) (m : Option Tag) :
    Has V (board V w a b s) (region (extra m)) (a * mass w s 0 * value (r V) (m.map fixed)) := by
  cases m with
  | none =>
    simp only [Option.map_none, value, mul_zero]
    simpa using (Has.independent (V := V) (D := board V w a b s) (p := region (extra none))
      (fun j : Fin 0 => j.elim0) (fun j => j.elim0) (fun _ => 0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0))
  | some t =>
    exact Has.point (center t) List.mem_cons_self
      (mul_nonneg (mul_nonneg ha (mass_nonneg hw _ _)) (pow_nonneg (r_pos V).le _)) rfl

lemma unpushed (hw : Valid V w) (hi : i ∉ s) (hx : Supported s xs)
    (h : Has V (board V w a b s) (region xs) v) :
    Has V (board V w a b (i::s)) (region xs) ((w i).1 * v) := by
  apply h.scaled (hw i).1 id (fun _ => id)
  · exact fun _ _ _ _ _ _ k => ⟨k.1, fun j e => k.2 j (List.mem_cons_of_mem _ e)⟩
  · intro x ex
    simp only [board, id, mass_cons, factor, hx ex i hi, Bool.false_eq_true, ↓reduceIte]
    ring

lemma pushed (hw : Valid V w) (hi : i ∉ s)
    (h : Has V (board V w a b s) (region xs) v) :
    Has V (board V w a b (i::s)) (region (xs.map (push i))) ((w i).2 * v) := by
  apply h.scaled (hw i).2.1 (push i) (fun _ e => List.mem_map_of_mem e)
  · exact fun _ _ _ _ _ _ => push_read hi
  · intro x _
    have hm : mass w s (push i x).mask = mass w s x.mask := by
      unfold mass
      congr 1
      apply List.map_congr_left
      intro j hj
      have hij : i ≠ j := by rintro rfl; contradiction
      rw [factor, push_ne hij]
      rfl
    simp only [board, mass_cons, factor, push_eq, ↓reduceIte, hm]
    unfold push
    ring

lemma join {u z : ℝ} (hw : Valid V w) (hi : i ∉ s) (hy : Supported s ys)
    (h : Safe s xs ys zs)
    (X : Has V (board V w a b s) (region xs) v)
    (Y : Has V (board V w a b s) (region ys) u)
    (Z : Has V (board V w a b s) (region zs) z) :
    Has V (board V w a b (i::s)) (region (ys ++ xs.map (push i) ++ zs.map (push i)))
      (V.B ((w i).1 * u + (w i).2 * v) ((w i).2 * z)) := by
  have U := (unpushed hw hi hy Y).together (pushed hw hi X) (symm _)
    (zero_zero_one hi hy xs) (Avoid.push_two hi h.left)
  apply U.binary (pushed hw hi Z) (symm _)
  · intro x e
    exact List.mem_append_left _ (List.mem_append.mpr e)
  · intro x e
    exact List.mem_append_right _ e
  · intro x y z ex ey ez f
    have k : Avoid (read (i::s)) (region (xs.map (push i))) (region (zs.map (push i)))
        (region ys) :=
      Avoid.push_two hi (fun ⦃_ _ _⦄ ex ez ey f => h.cross ex ey ez ((symm _).right f))
    rcases ex with ex|ex <;> rcases ey with ey|ey
    · exact zero_zero_one hi hy zs ex ey ez f
    · exact k ey ez ex ((symm _).rotate f)
    · exact k ex ez ey ((symm _).right f)
    · exact Avoid.push_all hi h.right ex ey ez f

namespace Plan

def price (V : Valuation) (w : Inputs) (a b : ℝ) : Plan → ℝ
  | tip => b
  | fork i m l u =>
    V.B ((w i).1 * price V w a b l +
      (w i).2 * (a * mass w l.positions 0 * value (r V) (cost m)))
      ((w i).2 * price V w a b u)

lemma has (hw : Valid V w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {T : Plan} {j p : Bool} (h : T.check j p) :
    Has V (board V w a b T.positions) (region (T.table j p)) (T.price V w a b) := by
  induction T generalizing p with
  | tip =>
    refine Has.point (p := region (table j tip p)) ⟨if p then 2 else 1, 0, 3, 3⟩ List.mem_cons_self hb ?_
    cases p <;> simp [board, positions, fixed, price]
  | fork i m l u L U =>
    obtain ⟨hi,he,hc,hk,hl,hu⟩ := check_fork.mp h
    have R := U hu
    rw [board_permute V w a b he] at R
    have X := extra_has (b := b) hw ha l.positions (choose j m)
    rw [hc] at X
    exact join hw hi (supported hl)
      (clear_safe (extra_centers _) (supported hl) ((supported hu).permute he) hk) X (L hl) R

/-- Every accepted plan yields a two-variable price inequality. -/
theorem inequality (hw : Valid V w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {T : Plan} (h : T.ok) :
    V.F (a * mass w T.positions 0 * r V ^ 2) (T.price V w a b) ≤ V.F a b := by
  simp only [ok, Bool.and_eq_true] at h
  obtain ⟨⟨hl,hr⟩,hc⟩ := h
  have safe := clear_safe (extra_centers _) (supported hl) (supported hr) hc
  exact bound hw ha hb ((extra_has hw ha _ (some (0,0))).signed (has hw ha hb hl)
    (has hw ha hb hr) (symm _) safe.left safe.right safe.cross)

end Plan
end Shannon.Marker
