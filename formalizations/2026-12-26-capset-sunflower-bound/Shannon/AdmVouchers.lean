module

public import Shannon.AdmStatement

@[expose] public section

/-!
# Multiplicities on the boundary of a calculation

A voucher has an address and one or more multiplicities. The low four
bits select a coefficient, the remaining bits specify its multiplicity.
We can charge a list of vouchers at their recorded addresses or at
consecutive addresses. Equal rows give equal payments.
-/

namespace Shannon.Adm.Partition
open Tensor Reverse Reverse.Digits

structure Voucher where
  addr : ℕ
  uses : List ℕ

namespace Report

def request (s : Report) (w n : ℕ) : Report :=
  {s with pending := s.pending+w, top := s.top+n}

lemma request_use {i k : ℕ} (b : Ledger) (hi : i < 2^16) (hk : k < 16) (n) :
    report (b.use i k n) =
      (report b).request (n <<< (line*i + width*k)) n := by
  simp only [report,request,Ledger.use,Vault.add,hi,hk,and_self,dite_true,add_assoc]

lemma more (s : Report) (u v a b : ℕ) :
    (s.request u a).request v b = s.request (u+v) (a+b) := by simp [request,add_assoc]

lemma none (s : Report) : s.request 0 0 = s := by simp [request]

end Report

namespace Voucher

def emit (i : ℕ) (l : List ℕ) (b : Ledger) :=
  l.foldr (fun v c => c.use i (v%16) (v/16)) b

def word (l : List ℕ) :=
  l.foldr (fun v n => ((v/16) <<< (width*(v%16))) + n) 0

def cost (l : List ℕ) := l.foldr (fun v n => v/16+n) 0

lemma emit_report {i : ℕ} (hi : i < 2^16) (l : List ℕ) (b : Ledger) :
    report (emit i l b) = (report b).request (word l <<< (line*i)) (cost l) := by
  induction l with
  | nil => simp [emit,word,cost,Report.none]
  | cons v l ih =>
    change report ((emit i l b).use i (v%16) (v/16)) = _
    rw [Report.request_use _ hi (Nat.mod_lt _ (by decide)),ih,Report.more,←shift_line]
    simp only [word,cost,List.foldr_cons,Nat.shiftLeft_eq,add_mul]
    rw [add_comm,add_comm (v/16)]

lemma emit_value {x y : ℕ → ℝ} {i j : ℕ} (e : Copies x y i j)
    (l : List ℕ) (a b : Ledger) :
    (emit i l a).value x - a.value x = (emit j l b).value y - b.value y := by
  induction l with
  | nil => simp [emit]
  | cons v l ih =>
    have hk : v%16 < 16 := Nat.mod_lt _ (by decide)
    change ((emit i l a).use i (v%16) (v/16)).value x - _ =
      ((emit j l b).use j (v%16) (v/16)).value y - _
    rw [Ledger.value_use _ _ e.source hk,Ledger.value_use _ _ e.dest hk,e.same _ hk]
    linarith only [ih]

def serial (l : List Voucher) (m : ℕ) (b : Ledger) : Ledger :=
  match l with
  | [] => b
  | p::ps => emit m p.uses (serial ps (m+1) b)

def indexed (l : List Voucher) (b : Ledger) :=
  l.foldr (fun p c => emit p.addr p.uses c) b

def bundle (l : List Voucher) :=
  l.foldr (fun p n => word p.uses + (n <<< line)) 0

def top (l : List Voucher) := l.foldr (fun p n => cost p.uses+n) 0

def spread (l : List Voucher) (offset : ℕ) :=
  l.foldr (fun p n => (word p.uses <<< (line*(p.addr-offset))) + n) 0

lemma shift_dist (a b n : ℕ) :
    (a+b) <<< n = (a <<< n) + (b <<< n) := by simp only [Nat.shiftLeft_eq,add_mul]

lemma serial_report (l : List Voucher) (b : Ledger) {m : ℕ}
    (h : m+l.length ≤ 2^16) :
    report (serial l m b) =
      (report b).request (bundle l <<< (line*m)) (top l) := by
  induction l generalizing m with
  | nil => simp [serial,bundle,top,Report.none]
  | cons p l ih =>
    rw [List.length_cons] at h
    rw [serial,emit_report (show m < 2^16 by omega),ih (by omega),Report.more]
    simp only [bundle,top,List.foldr_cons,shift_dist]
    rw [add_comm,add_comm (cost p.uses),←Nat.shiftLeft_add,show line*(m+1)=line+line*m by rw [Nat.mul_succ,add_comm]]

lemma indexed_report (l : List Voucher) (b : Ledger) {o : ℕ}
    (h : ∀ p ∈ l, o ≤ p.addr ∧ p.addr < 2^16) :
    report (indexed l b) =
      (report b).request (spread l o <<< (line*o)) (top l) := by
  induction l with
  | nil => simp [indexed,spread,top,Report.none]
  | cons p l ih =>
    obtain ⟨hp,hq⟩ := h p List.mem_cons_self
    change report (emit p.addr p.uses (indexed l b)) = _
    rw [emit_report hq,ih (fun _ h' => h _ (List.mem_cons_of_mem _ h')),Report.more]
    simp only [spread,top,List.foldr_cons,shift_dist]
    rw [add_comm,add_comm (cost p.uses),←Nat.shiftLeft_add,←mul_add,Nat.sub_add_cancel hp]

/-- The first row is read at the voucher address and the second at the
corresponding consecutive address. -/
def Linked (x y : ℕ → ℝ) (l : List Voucher) (m : ℕ) :=
  ∀ i p, l[i]? = some p → Copies x y p.addr (m+i)

lemma linked_value {x y : ℕ → ℝ} {l : List Voucher} {m : ℕ} (h : Linked x y l m)
    (a b : Ledger) :
    (indexed l a).value x - a.value x = (serial l m b).value y - b.value y := by
  induction l generalizing m with
  | nil => simp [serial,indexed]
  | cons p l ih =>
    have hh := h 0 p rfl
    have g : Linked x y l (m+1) := by
      intro i q hi
      rw [show m+1+i = m+(i+1) by omega]
      exact h (i+1) q hi
    change (emit p.addr p.uses (indexed l a)).value x - _ =
      (emit m p.uses (serial l (m+1) b)).value y - _
    have r := emit_value hh p.uses (indexed l a) (serial l (m+1) b)
    rw [Nat.add_zero] at r
    linarith only [r,ih g]


noncomputable def redirect (x y : ℕ → ℝ) (l : List Voucher) (m i : ℕ) :=
  if i%2 = 1 ∧ m ≤ i/32 then
    match l[i/32-m]? with
    | some p => row x p.addr (i/2%16)
    | none => y i
  else y i

lemma preserves (x y : ℕ → ℝ) (l : List Voucher) (m : ℕ) :
    Preserves m y (redirect x y l m) := by
  refine ⟨fun k => ?_,fun i hi k hk => ?_⟩
  · unfold redirect
    rw [ite_eq_right (by omega)]
  · unfold row redirect
    rw [ite_eq_right (by omega)]

lemma linked_redirect (x y : ℕ → ℝ) {l : List Voucher}
    (h : ∀ p ∈ l, p.addr < 2^16) {m : ℕ} (e : m + l.length ≤ 2^16) :
    Linked x (redirect x y l m) l m := by
  intro i p hp
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hp
  refine ⟨h p (List.mem_of_getElem? hp),by omega,?_⟩
  intro k hk
  unfold row redirect
  let n := 2 * (16 * (m+i)+k)+1
  rw [ite_eq_left (by omega),show n/32-m=i by omega,hp,show n/2%16=k by omega]
  rfl

lemma Linked.changeSource {x y z : ℕ → ℝ} {l : List Voucher} {m n : ℕ}
    (h : Linked x y l m) (hp : ∀ p ∈ l, p.addr < n) (e : Preserves n x z) :
    Linked z y l m := by
  intro i p hi
  have u := h i p hi
  exact ⟨u.source,u.dest,fun k hk => (u.same k hk).trans
    (e.2 p.addr (hp _ (List.mem_of_getElem? hi)) k hk).symm⟩

lemma Linked.changeTarget {x y z : ℕ → ℝ} {l : List Voucher} {m : ℕ}
    (h : Linked x y l m) (e : Preserves (m+l.length) y z) :
    Linked x z l m := by
  intro i p hi
  have u := h i p hi
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hi
  exact ⟨u.source,u.dest,fun k hk => (e.2 (m+i) (by omega) k hk).trans (u.same k hk)⟩

end Voucher

/-- Grouping nearby addresses keeps the intermediate integers short. -/
structure Parcel where
  start : ℕ
  items : List Voucher

namespace Parcel

def entries (l : List Parcel) := l.flatMap Parcel.items
def packAll (l : List Parcel) :=
  l.foldr (fun p n => (Voucher.spread p.items p.start <<< (line*p.start)) + n) 0

def Eligible (l : List Parcel) (m : ℕ) :=
  ∀ p ∈ l, ∀ q ∈ p.items, p.start ≤ q.addr ∧ q.addr < m

instance (l : List Parcel) (m : ℕ) : Decidable (Eligible l m) := by
  unfold Eligible
  infer_instance

variable {l : List Parcel} {m : ℕ}

lemma Eligible.less (h : Eligible l m) : ∀ p ∈ entries l, p.addr < m := by
  intro p hp
  obtain ⟨g,hg,r⟩ := List.mem_flatMap.mp hp
  exact (h _ hg _ r).2

lemma Eligible.packed (h : Eligible l m) (hm : m ≤ 2^16) (b : Ledger) :
    report (Voucher.indexed (entries l) b) =
      (report b).request (packAll l) (Voucher.top (entries l)) := by
  induction l with
  | nil => simp [entries,packAll,Voucher.indexed,Voucher.top,Report.none]
  | cons p l ih =>
    have e := h p List.mem_cons_self
    have hp : ∀ q ∈ p.items, p.start ≤ q.addr ∧ q.addr < 2^16 :=
      fun q hq => ⟨(e q hq).1,(e q hq).2.trans_le hm⟩
    have hg : Eligible l m := fun r hr => h r (List.mem_cons_of_mem _ hr)
    have k : entries (p::l) = p.items ++ entries l := rfl
    have u : Voucher.indexed (p.items ++ entries l) b =
        Voucher.indexed p.items (Voucher.indexed (entries l) b) := by
      simp only [Voucher.indexed,List.foldr_append]
    have g : Voucher.top (p.items ++ entries l) = Voucher.top p.items + Voucher.top (entries l) := by
      generalize p.items = a
      induction a <;> simp_all only [List.nil_append,Voucher.top,List.foldr_nil,zero_add,
        List.cons_append,List.foldr_cons,add_assoc]
    rw [k,u,Voucher.indexed_report _ _ hp,ih hg,Report.more,g]
    simp only [packAll,List.foldr_cons,add_comm]

end Parcel
end Shannon.Adm.Partition
