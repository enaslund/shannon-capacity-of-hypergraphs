module

public import F2Corners.Histogram
public import F2Corners.Separation

/-!
# A finite certificate on six tokens per color

A row is a natural number written as xx_yy_zz_mmmmmmmm, where
the last eight digits give the multiplicity. The three pair tables
supply a separator. We check its inequalities on the full cube,
skipping the remaining coordinates once one price exceeds the base.
-/

@[expose] public section
namespace F2Corners.Certificate

open Histogram

abbrev Sym := Fin 96

def sym (n : ℕ) : Sym := ⟨n % 96, Nat.mod_lt _ (by decide)⟩

def pigment (a : Sym) : Color :=
  fun i => if (a.val / 6).testBit i.val then 1 else 0

def weight (r : ℕ) := r % 100_000_000

def row (r : ℕ) : Triple Sym :=
  let k := r / 100_000_000
  (sym (k / 10000), sym (k / 100 % 100), sym (k % 100))

def word (l : List ℕ) : Pos l weight → Triple Sym := row ∘ get l weight

def index (p : Sym × Sym) := 96 * p.1.val + p.2.val

theorem index_inj : Function.Injective index := by
  rintro ⟨i,j⟩ ⟨k,m⟩ eq
  simp only [index] at eq
  simp only [Prod.mk.injEq, Fin.ext_iff]
  constructor <;> omega

def colorIndex (v : Color) :=
  Nat.pair (Nat.pair (v 0).val (v 1).val) (Nat.pair (v 2).val (v 3).val)

theorem colorIndex_inj : Function.Injective colorIndex := by
  intro v w eq
  simp only [colorIndex, Nat.pair_eq_pair, (ZMod.val_injective 2).eq_iff] at eq
  funext i
  fin_cases i
  · exact eq.1.1
  · exact eq.1.2
  · exact eq.2.1
  · exact eq.2.2

def key (t : Triple Sym) := 96 * index (xy t) + (z t).val

lemma distinct {l : List ℕ} (h : (l.map (key ∘ row)).IsChain (· < ·)) :
    l.Pairwise (fun a b => row a ≠ row b) :=
  (List.pairwise_map.mp h.pairwise).imp fun h eq => h.ne (congrArg key eq)

/-- Decode one sparse row of the pair table. Each 72-bit record
contains an 8-bit column index and a 64-bit payload. -/
def unpack : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, r => if r = 0 then 0 else
    (((r >>> 8) % 2^64) <<< (64 * (r % 256))) + unpack n (r >>> 72)

def base : ℕ := 3 * 2^52

/-- Expanding the rows before lookup lets the kernel share their values. -/
def payload (table : List ℕ) (i j : Sym) : ℕ :=
  let r := (table.map (unpack 96))[i.val]?.getD 0
  (r >>> (64 * j.val)) % 2^64

/-- A missing pair costs more than the base. A nonzero payload
gives the price, two bits for the level and eight bits for the tip. -/
def edge (table : List ℕ) (p : Sym × Sym) : Edge Sym :=
  let v := payload table p.1 p.2
  ⟨if v = 0 then base + 1 else v >>> 10, (v >>> 8) % 4, sym (v % 256)⟩

def separator (a b d : List ℕ) : Separator Sym :=
  ⟨base, edge a, edge b, edge d⟩

variable (P : Separator Sym)

instance (t : Triple Sym) : Decidable (P.ValidAt t) := by
  unfold Separator.ValidAt
  infer_instance

def all (f : Sym → Bool) := (List.range 96).all (fun i => f (sym i))

lemma of_all {f : Sym → Bool} (h : all f) (i : Sym) : f i := by
  have e : sym i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact e ▸ (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt) : f (sym i.val))

variable (a b d : List ℕ)

/-- Check one quarter of the cube. Only the tight triples need
the more expensive level and tip tests. -/
def check (q : Fin 4) :=
  (List.range 24).all fun r =>
    let i := sym (24 * q.val + r)
    all fun j =>
      let w := payload d i j
      w == 0 || all fun k =>
        let u := payload a j k
        let v := payload b i k
        u == 0 || v == 0 || base < (u >>> 10) + (v >>> 10) + (w >>> 10) ||
          decide ((separator a b d).ValidAt (i,j,k))

theorem valid (h : ∀ q, check a b d q) : ∀ t, (separator a b d).ValidAt t := by
  rintro ⟨i,j,k⟩
  have hr := List.all_eq_true.mp (h ⟨i.val / 24, by omega⟩)
    (i.val % 24) (List.mem_range.mpr (by omega))
  have e : sym (24 * (i.val / 24) + i.val % 24) = i := Fin.ext (by dsimp [sym]; omega)
  dsimp only at hr
  rw [e] at hr
  have hj := of_all hr j
  simp only [Bool.or_eq_true, beq_iff_eq] at hj
  by_cases low : (separator a b d).cost (i,j,k) ≤ base
  · simp only [Separator.cost, separator, edge, xy, xz, yz, x, y, z] at low
    have hw : payload d i j ≠ 0 := by intro he; simp only [he, ite_true] at low; omega
    have hk := of_all (hj.resolve_left hw) k
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
    split_ifs at low <;> first | omega | exact hk.resolve_left (by omega)
  · have gt := lt_of_not_ge low
    exact ⟨gt.le, fun eq => (gt.ne' eq).elim⟩

def admissible (r : ℕ) : Bool :=
  let t := row r
  decide (P.cost t = P.base) &&
    decide (∀ i, pigment (x t) i + pigment (y t) i = pigment (z t) i)

theorem properties (l : List ℕ) (h : ∀ t, P.ValidAt t) (hl : l.all (admissible P)) :
    Colored (word l) pigment ∧ ∀ n, Rigid (rep n (word l)) := by
  have ok (i : Pos l weight) := List.all_eq_true.mp hl _ (l.get_mem i.1)
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨fun i => funext (ok i).2, fun _ => P.rigid h (fun i => (ok i.2).1)⟩

end F2Corners.Certificate
