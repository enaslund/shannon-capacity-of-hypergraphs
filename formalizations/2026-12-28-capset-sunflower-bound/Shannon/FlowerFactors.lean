module

public import Shannon.FlowerAxes
public import Shannon.FlowerBoard

@[expose] public section

/-!
# Input positions of the interleaving calculation

Selector 0 denotes the shell priced by `P`, and 1 the equal-weight
signed triple. The remaining selectors refer to a contact and a
possible exchange of its two symmetric coordinates. Only a binary
position has a nontrivial refund.
-/

namespace Shannon.Flower.Wide.Parity
open Tensor Target Region Adm.Partition

def small (g : Kind) (i : Fin 4) := Fin.ofNat g.size i.val

def item (g : Kind) (r : g.Index → Quote) (pay : Quote) : Item := ⟨g,r ∘ small g,pay⟩

def regular (b : Book) (g : Kind) (c : ℕ) :=
  item g (b.atPoint (c/2) g ∘ g.order (side c)) 1

def select (b : Book) : ℕ → Item
  | 0 => item .shell (fun j => b.inv 0 * ![6,1,10,10] j) 1
  | 1 => item .tri (fun _ => b.inv 2 * 1) 1
  | c+2 =>
    let g := b.kind (c/2)
    if g = .bin then item .bin ![b.tick (c/2),1] (b.atPoint (c/2) .bin 1)
    else regular b g c

def table (b : Book) (data : ℕ) : Table := fun i => select b (word 10 data i)

private def Realized {b : Book} (M : Panel b) (a : Item) :=
  ∃ (w : Fin 4 → ℝ) (p : ℝ), (∀ j, M.L (a.value j) (w j)) ∧
    (a.kind = .bin → w 1 = 1) ∧ 0 < p ∧ M.L a.pay p⁻¹ ∧
    Costs M.V (⟨rel a.kind,w⟩ : Host (Fin 4)) p

variable {b : Book} (M : Panel b) {g : Kind}

private lemma make {a : g.Index → Quote} {x : g.Index → ℝ} {r : Quote} {p : ℝ}
    (h : ∀ i, M.L (a i) (x i)) (hx : 0 < x 0)
    (e : g = .bin → x (small g 1) = 1)
    (hp : 0 < p) (hr : M.L r p⁻¹) (hu : g.model.price M.V x ≤ p) :
    Realized M (item g a r) := by
  have u := ground_cost M.V g.model (fun i => (h i).nonneg) ⟨_,hx⟩
  refine ⟨x ∘ small g,p,fun _ => h _,e,hp,hr,?_⟩
  obtain ⟨X,hX,t⟩ := u
  exact (show Costs _ _ p from ⟨X,hX.trans hu,t⟩).map (D := ground g.model x)
    (small g) (fun _ _ _ => id) (fun _ => rfl)

private lemma unit {a : g.Index → Quote} {x : g.Index → ℝ} {i : ℕ}
    (hg : g ≠ .bin) (h : ∀ j, M.L (a j) (x j)) (hx : 0 < x 0)
    (u : g.model.price M.V x ≤ M.coord i) :
    Realized M (item g (fun j => b.inv i*a j) 1) := by
  have p : 0 < M.coord i := lt_of_lt_of_le (by norm_num) (M.range i).1
  refine make M (fun j => (M.inverse i).mul (h j)) (mul_pos (inv_pos.mpr p) hx)
    (fun e => (hg e).elim) zero_lt_one (by rw [inv_one]; exact M.one) ?_
  rw [Model.scale _ _ _ (inv_pos.mpr p).le]
  exact (inv_mul_le_iff₀ p).mpr (by rwa [mul_one])

private lemma realize (j : ℕ) : Realized M (select b j) := by
  match j with
  | 0 =>
    refine unit M (g := .shell) (i := 0) (a := ![6,1,10,10]) (x := ![6,1,10,10])
      (by decide) ?_ (show (0:ℝ) < 6 by norm_num) M.g.hP
    intro j
    change Fin 4 at j
    fin_cases j
    · exact M.six
    · exact M.one
    · exact M.ten
    · exact M.ten
  | 1 =>
    exact unit M (g := .tri) (i := 2) (x := fun _ => 1) (a := fun _ => 1) (by decide)
      (fun _ => M.one) zero_lt_one (by
        change signed.price M.V (fun _ => 1) ≤ A M.V 1 1 1
        have e : (fun _ : Fin 3 => (1:ℝ)) = ![1,1,1] := by funext i; fin_cases i <;> rfl
        rw [e]
        exact le_rfl)
  | c+2 =>
    rw [select]
    split
    · refine make M (g := .bin) (x := ![M.axis (c/2),1]) ?_ (M.axis_pos _)
        (fun _ => rfl) (inv_pos.mpr (M.xp (c/2) .bin 1)) ?_ (M.fee_eq _).le
      · intro i
        change Fin 2 at i
        fin_cases i
        · exact M.tick _
        · exact M.one
      · rw [inv_inv]
        exact M.point _ _ _
    next h =>
      let g := b.kind (c/2)
      exact make M (x := M.x (c/2) g ∘ g.order (side c)) (fun _ => M.point _ _ _)
        (M.xp _ _ _) (fun e => (h e).elim) zero_lt_one (by rw [inv_one]; exact M.one)
        (Kind.contact_order (M.law (c/2) g) (side c)).unit.le

theorem exists_world (data : ℕ) : Nonempty (World M (table b data)) := by
  choose w p h e u g r using fun i => realize M (word 10 data i)
  exact ⟨⟨w,p,h,e,u,g,r⟩⟩

end Shannon.Flower.Wide.Parity
