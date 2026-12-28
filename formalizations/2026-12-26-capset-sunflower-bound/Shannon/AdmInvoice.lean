module

public import Shannon.AdmExchange

@[expose] public section

/-!
# Checking one part of the calculation

Each part starts from the estimates recorded on its invoice. We execute
the instructions, match its outputs, and settle all charges backwards.
The checker compares these payments with the stated invoice, including
all the original inputs and the imported estimates. Either multiplicity
column is a list of integers, with a twelve-bit coordinate and the
multiplicity above it.
-/

namespace Shannon.Adm.Partition
open Tensor AdmCircuit Reverse

structure Invoice where
  start : ℕ
  incoming : List Parcel
  outgoing : List Voucher
  pos : List ℕ
  neg : List ℕ
  credit : ℕ
  debit : ℕ

structure Part where
  rows : List ℕ
  tests : List ℕ
  assumeBound : Bool

namespace Invoice

def column (l : List ℕ) : Column (2^12) :=
  l.foldl (fun p z => p.add (z%4096) (z >>> 12)) .zero

variable (a : Invoice)

def finish := a.start + a.outgoing.length
def imports := Parcel.entries a.incoming

def fixed : Ledger := ⟨column a.pos,column a.neg,.zero,a.credit,a.debit⟩

def localCost :=
  (report a.fixed).request (Voucher.bundle a.imports) (Voucher.top a.imports)

def demand :=
  (report a.fixed).request (Parcel.packAll a.incoming) (Voucher.top a.imports)

def supply :=
  Report.blank.request (Voucher.bundle a.outgoing <<< (Digits.line*a.start)) (Voucher.top a.outgoing)

def seed (store : Store) : Program := ⟨Voucher.load store a.imports 0 .nil,id⟩

def result (s : Book) (c : Catalog) (store : Store) (p : Part) :=
  run s c (a.seed store) p.rows

def collect (s : Book) (c : Catalog) (store : Store) (p : Part) :=
  let r := a.result s c store p
  let u := charges s c.contacts r.table p.tests
  let b := r.collect (Voucher.indexed a.outgoing u)
  if p.assumeBound then claim s b else b

def Checks (s : Book) (c : Catalog) (store : Store) (p : Part) :=
  a.finish ≤ 2^16 ∧ a.imports.length ≤ 2^10 ∧ Parcel.Eligible a.incoming a.start ∧
  Voucher.inspect (a.result s c store p).table store a.start a.outgoing = true ∧
  (report (a.collect s c store p)).agrees a.localCost

instance (s : Book) (c : Catalog) (store : Store) (p : Part) :
    Decidable (a.Checks s c store p) := by
  unfold Checks
  infer_instance

variable {a} {s : Book} {c : Catalog} {store : Store} {p : Part}

lemma fixed_value {x y : ℕ → ℝ} (a : Invoice) (h : Agrees x y) :
    a.fixed.value y = a.fixed.value x := by
  unfold Agrees at h
  simp only [Ledger.value,fixed,Vault.zero,Reverse.total,Reverse.due,
    Ledger.contribution,h,Nat.cast_zero,zero_mul,Finset.sum_const_zero]

lemma local_eq (a : Invoice) (h : a.imports.length ≤ 2^10) :
    report (Voucher.serial a.imports 0 a.fixed) = a.localCost := by
  rw [Voucher.serial_report _ _ (by omega)]
  simp [localCost]

lemma bound {V : Global adm} {y : ℕ → ℝ} {f : Family}
    (h : Live V s y f) (a : Invoice) (c : Catalog) (store : Store) (p : Part)
    (e : capacity (Ak 2) ≤ 1.929389206059749833994664655182) :
    (a.collect s c store p).value y ≤
      ((a.result s c store p).collect (Voucher.indexed a.outgoing
        (charges s c.contacts (a.result s c store p).table p.tests))).value y := by
  simp only [collect]
  split
  · exact h.claim e _
  · exact le_rfl

theorem checked (v : a.Checks s c store p) :
    Transfer s c store a.start a.finish a.demand a.supply := by
  obtain ⟨hn,hi,hm,ok,hb⟩ := v
  have h₀ : a.start ≤ a.finish := Nat.le_add_right _ _
  have h₁ := h₀.trans hn
  have f : ∀ q ∈ a.imports, q.addr < a.start := hm.less
  refine ⟨h₀,?_⟩
  intro V x u d w bad h hc hw ha
  let y := Voucher.redirect x x a.imports 0
  have ey : Agrees x y := (Voucher.preserves x x a.imports 0).1
  have k : Voucher.Linked x y a.imports 0 :=
    Voucher.linked_redirect x x (fun _ e => (f _ e).trans_le h₁) (by omega)
  obtain ⟨hload,hfill⟩ := Voucher.loaded ha k f (by omega) Table.stable_nil Table.filled_nil
  have e : Program.Supported V y w (a.seed store) :=
    ⟨y,fun _ => rfl,hload,fun _ => le_rfl⟩
  have w₁ : ∀ z, Agrees y z → MatchWorld V s z w :=
    fun z l => hw z fun j => (l j).trans (ey j)
  obtain ⟨z,hz,good,pay⟩ := (h.change ey).run (hc.change ey) w₁ p.rows e
  have full : (a.result s c store p).table.Filled :=
    Table.Filled.run (p := a.seed store) hfill p.rows
  obtain ⟨hz₁,hz₂⟩ := Voucher.exported ha ok hn good.safe full
  let t := Voucher.redirect z x a.outgoing a.start
  have ht : Preserves a.start x t := Voucher.preserves z x _ _
  refine ⟨t,ht,hz₁,fun r hr => ?_⟩
  have kr := k.changeSource f (ht.chain hr h₀)
  have zr := hz₂.changeTarget hr
  let C := charges s c.contacts (a.result s c store p).table p.tests
  have ch : C.value z ≤ 0 :=
    ((h.change ey).change hz).charges ((hc.change ey).change hz) good.safe p.tests
  have cost : (a.collect s c store p).value y ≤
      (Voucher.indexed a.outgoing C).value z :=
    (bound (h.change ey) a c store p bad).trans (pay _)
  rw [←a.local_eq hi] at hb
  rw [Report.agrees_value hb y] at cost
  have eq := Voucher.linked_value kr a.fixed a.fixed
  rw [fixed_value _ ey,fixed_value _ (ht.chain hr h₀).1] at eq
  have le := Voucher.linked_value zr C Ledger.zero
  rw [Ledger.value_zero,sub_zero] at le
  refine ⟨Voucher.indexed a.imports a.fixed,Voucher.serial a.outgoing a.start Ledger.zero,
    hm.packed h₁ _,Voucher.serial_report _ _ hn,?_⟩
  rw [←le]
  exact (sub_left_inj.mp eq).le.trans (cost.trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right ch)))

end Invoice
end Shannon.Adm.Partition
