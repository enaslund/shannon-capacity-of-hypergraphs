module

public import F5Lines.Positions

/-!
# A full block with checksum

Include the checksum as an independent coordinate. Every center is
removed from just one of the eleven plain copies, and supplies one marked
copy for each selected site.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Mark
open Box Finset
open scoped Classical

abbrev Hue := Fin 11
abbrev Key := ZMod 11
abbrev Word (t : ℕ) := Hue → Chunk t
abbrev Site (t : ℕ) := Hue ×ₗ Fin t

variable {t : ℕ}

def address (a : Site t) : Key := (ofLex a).1.val
def atSite (w : Word t) (a : Site t) := w (ofLex a).1 (ofLex a).2
def R (w : Word t) := ∑ c, (stats (w c)).r
def N (w : Word t) := ∑ c, (stats (w c)).num
def check (w : Word t) := checksum address (base ∘ atSite w)
abbrev good (w : Word t) := R w % 12 = 2 ∧ 6 ≤ N w
abbrev selected (w : Word t) (a : Site t) :=
  (ofLex a).2 ∈ sites (w (ofLex a).1)

theorem N_le (w : Word t) : N w ≤ 22 := by
  apply le_trans (sum_le_sum (s := univ) fun i _ => num_le (w i))
  simp [Hue]

theorem selected_card (w : Word t) : #{a | selected w a} = N w := by
  rw [card_filter, ← Equiv.sum_comp toLex, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  change ∑ j, (if j ∈ sites (w c) then 1 else 0) = _
  rw [← card_filter, filter_mem_eq_inter, univ_inter, sites_card]

theorem selected_ok {w : Word t} {b a : Site t} (hb : selected w b) (ha : a < b)
    (hn : atSite w a ≠ 0) (h : address a = address b) :
    atSite w a = atSite w b ∧
      ∀ k, k ≠ a → k ≠ b → atSite w k = atSite w b → address b ≠ address k := by
  have eq {x y : Site t} (e : address x = address y) : (ofLex x).1 = (ofLex y).1 := by
    have he := congrArg ZMod.val e
    simpa [address, ZMod.val_natCast, Nat.mod_eq_of_lt (ofLex x).1.isLt,
      Nat.mod_eq_of_lt (ofLex y).1.isLt, Fin.ext_iff] using he
  have he := eq h
  have hl := ((Prod.Lex.lt_iff.mp ha).resolve_left (not_lt.mpr he.ge)).2
  unfold atSite at hn ⊢
  rw [he] at hn ⊢
  obtain ⟨hx, hk⟩ := (site_ok _ hb).2 _ hl hn
  refine ⟨hx, fun k h₁ h₂ hw hc => ?_⟩
  rw [← eq hc] at hw
  exact hk _ (fun e => h₁ (ofLex.injective (Prod.ext ((eq hc).symm.trans he.symm) e)))
    (fun e => h₂ (ofLex.injective (Prod.ext (eq hc).symm e))) hw

abbrev Token (t : ℕ) := Word t × (Key ⊕ Site t)

def allowed (p : Token t) : Prop :=
  match p.2 with
  | .inl c => ¬(good p.1 ∧ check p.1 = c)
  | .inr a => good p.1 ∧ selected p.1 a

abbrev Entry (t : ℕ) := {p : Token t // allowed p}

def tag (i : Entry t) : Bool := i.val.2.isRight
def label (i : Entry t) : Key := i.val.2.elim id (fun _ => check i.val.1)
def output (i : Entry t) (a : Site t) : F :=
  (if i.val.2 = .inr a then extra else base) (atSite i.val.1 a)

theorem restore (i : Entry t) (a) : undo (output i a) = base (atSite i.val.1 a) := by
  unfold output
  split
  · exact (show ∀ d, undo (extra d) = base d by decide) _
  · exact (show ∀ d, undo (base d) = base d by decide) _

theorem rank_output (i : Entry t) : totalRank (output i) = R i.val.1 := by
  simp only [totalRank, rank, restore]
  rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => (rank_eq _).symm

theorem check_output (i : Entry t) : checksum address (output i) = check i.val.1 := by
  have h : ∀ d, undo (base d) = base d := by decide
  simp only [check, checksum, sign, Function.comp_apply, restore, h]

theorem flag_iff (i : Entry t) (a) : flag (output i a) = true ↔ i.val.2 = .inr a := by
  unfold output
  by_cases h : i.val.2 = .inr a
  · rw [ite_eq_left h]
    have hs := i.property
    unfold allowed at hs
    rw [h] at hs
    exact iff_of_true ((show ∀ d, d ≠ 0 → flag (extra d) = true by decide)
      _ (site_ok _ hs.2).1) h
  · rw [ite_eq_right h]
    exact iff_of_false ((show ∀ d, flag (base d) ≠ true by decide) _) h

theorem recover {i j : Entry t} (h : ∀ a, undo (output i a) = undo (output j a)) :
    i.val.1 = j.val.1 := by
  simp only [restore] at h
  exact funext fun c => funext fun d => base_inj (h (toLex (c, d)))

theorem entry_ext {i j : Entry t} (he : label i = label j) (h : output i = output j) :
    i = j := by
  refine Subtype.ext (Prod.ext (recover fun a => by rw [h]) ?_)
  have hf (a : Site t) : i.val.2 = .inr a ↔ j.val.2 = .inr a := by
    rw [← flag_iff, ← flag_iff, h]
  unfold label at he
  cases u : i.val.2 with
  | inr a => exact ((hf _).mp u).symm
  | inl c =>
    cases v : j.val.2 with
    | inr a => have fe := u.symm.trans ((hf _).mpr v); contradiction
    | inl d => rw [u, v] at he; exact congrArg Sum.inl he

def ambient (t a b : ℕ) := diagonal Key ⊗₅ ((J a b).power t).power 11

def place (a b : ℕ) (i : Entry t) : (ambient t a b).A :=
  (label i, fun c d => output i (toLex (c, d)))

variable {a b : ℕ} {v : Row → Entry t}

theorem read (h : (ambient t a b).rel (place a b ∘ v)) :
    Reading (output ∘ v) (tag ∘ v) address := by
  have center (i) (hi : tag (v i) = true) : good (v i).val.1 ∧ check (v i).val.1 = label (v i) := by
    have hv := (v i).property
    unfold allowed at hv
    unfold tag at hi
    unfold label
    cases e : (v i).val.2 <;> rw [e] at hi hv
    · contradiction
    · exact ⟨hv.1, rfl⟩
  constructor
  · intro j
    exact h.2 (ofLex j).1 (ofLex j).2
  · intro i
    simp only [Function.comp_apply, flag_iff, tag]
    cases (v i).val.2 <;> simp
  · intro i j k hj hk
    exact Sum.inr.inj (((flag_iff _ _).mp hj).symm.trans ((flag_iff _ _).mp hk))
  · intro i hi
    rw [Function.comp_apply, rank_output]
    exact (center _ hi).1.1
  · intro i j hi hj
    simp only [Function.comp_apply, check_output]
    exact (center _ hi).2.trans ((h.1 i j).trans (center _ hj).2.symm)
  · intro i j hi hj hh
    have he := center _ hi
    have hv := (v j).property
    rw [recover hh, show label (v i) = label (v j) from h.1 i j] at he
    unfold allowed at hv
    change tag (v j) = false at hj
    unfold tag at hj
    unfold label at he
    cases e : (v j).val.2 <;> rw [e] at hj he hv
    · exact hv he
    · contradiction
  · intro i y x hf hx hn hc
    have hv := (v i).property
    unfold allowed at hv
    rw [(flag_iff _ _).mp hf] at hv
    simp only [Function.comp_apply, restore] at hn ⊢
    obtain ⟨he, hk⟩ := selected_ok hv.2 hx (fun e => hn (by rw [e]; rfl)) hc
    exact ⟨congrArg base he, fun k ha hb e => hk _ ha hb (base_inj e)⟩

theorem count_flat {p : Row → Bool} (hp : Flat p) : ones p = 0 ∨ ones p = 5 := by
  rw [flat_iff.mp hp]
  cases p 0 <;> simp [ones]

def layer (t a b : ℕ) : Layer (ambient t a b) (Entry t) where
  f := place a b
  hit := tag
  color i := if tag i then 0 else (bit (totalRank (output i) + 10)).toNat
  neutral _ h := ite_eq_left h
  uniform v h ht := by
    have hr := read (v := v) h
    suffices Flat (output ∘ v) from fun i j => entry_ext (h.1 i j) (this i j)
    by_cases e : (tag ∘ v) 0 = false
    · exact hr.ordinary fun i => (ht i 0).trans e
    have hu : ones (tag ∘ v) = 5 := by
      have : (tag ∘ v) 0 = true := Bool.eq_true_of_not_eq_false e
      rw [flat_iff.mp ht, this]; simp [ones]
    exact of_not_not fun hn => absurd (hr.pattern hn (Or.inr (Or.inr hu))).1
      (by rw [hu]; decide)
  single v h he := by
    have hr := read (v := v) h
    have hn : ¬Flat (output ∘ v) := fun e => by
      have := count_flat (hr.same e)
      omega
    have := (hr.pattern hn (Or.inl he)).1
    omega
  pair v h he := by
    have hr := read (v := v) h
    have hn : ¬Flat (output ∘ v) := fun e => by
      have := count_flat (hr.same e)
      omega
    obtain ⟨i, j, hi, hj, hb⟩ := (hr.pattern hn (Or.inr (Or.inl he))).2
    simp only [Function.comp_apply] at hi hj hb
    refine ⟨i, j, hi, hj, ?_⟩
    simp only [hi, hj, Bool.false_eq_true, ↓reduceIte]
    exact (show ∀ x y : Bool, x ≠ y → (x.toNat : ZMod 2) ≠ y.toNat by decide) _ _ hb

end Shannon.Lines.Mark
