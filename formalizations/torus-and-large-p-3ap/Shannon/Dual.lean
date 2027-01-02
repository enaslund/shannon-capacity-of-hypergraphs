module

public import Shannon.Receipts

@[expose] public section

/-! # Using one partition in both steps of the recursion

Both stages use the same columns. A single natural number stores two
consecutive lists of subtotals. The checker validates each separately.
-/

namespace Shannon.Row.Dual

variable (F : Profile) (P : Plan) (l r : Edge) (zs : List ℕ)

def candidate :=
  P.candidate F.beginSplit false l zs +
    (P.candidate F.endSplit false l zs <<< (192*P.count))

def checks (t : ℕ) :=
  P.checks F.beginSplit false l r zs t &&
  P.checks F.endSplit false l r zs (t >>> (192*P.count))

variable [regime : Policy]

def Earns (T U : Totals) :=
  Batch.Earns F.beginSplit false P.R P.count l r T ∧
  Batch.Earns F.endSplit false P.R P.count l r U

def Both (x y : Exact) :=
  Cover F.beginSplit false false x y ∧ Cover F.endSplit false true x y

variable {F P l r zs} {T U : Totals} {x y : Exact}

theorem earns {t : ℕ} (h : checks F P l r zs t) :
    Earns F P l r (Receipt.read t) (Receipt.read (t >>> (192*P.count))) :=
  ⟨Plan.earns (Bool.and_eq_true _ _ |>.mp h).1, Plan.earns (Bool.and_eq_true _ _ |>.mp h).2⟩

theorem Earns.join {m V W} (a : Earns F P l m T U) (b : Earns F P m r V W) :
    Earns F P l r (fun i => T i + V i) (fun i => U i + W i) :=
  ⟨a.1.join b.1,a.2.join b.2⟩

theorem covers (h : Earns F P 0 P.R.W T U)
    (a : slab F.beginSplit false P.R P.count T (P.margins F.beginSplit))
    (b : slab F.endSplit true P.R P.count U (P.margins F.endSplit)) :
    Both F P.R.x.l P.R.x.r :=
  ⟨P.covers h.1 a,P.covers h.2 b⟩

theorem Both.join {v w} (a : Both F x v) (b : Both F w y) (h : Exact.le w v) :
    Both F x y := ⟨a.1.join b.1 h,a.2.join b.2 h⟩

theorem rows (b : Both F x y) (s : Cover.ends F.beginSplit x y)
    (t : Cover.ends F.endSplit x y) :
    F.beginSplit.Rows false false ∧ F.endSplit.Rows false true :=
  ⟨⟨x,y,b.1,s⟩,⟨x,y,b.2,t⟩⟩

end Shannon.Row.Dual
