module

public import Certificates
meta import Certificates

@[expose] public section

/-!
# Numerical applications of the certificate theorems

Optional compiled replay. These proofs extend the trust boundary to the
Lean compiler. Neither the Solution nor the Challenge imports this module.
-/
namespace Shannon.Records

def s := Ledger.parseRows
  ((include_str "data/S2.fine.a.rows") ++ (include_str "data/S2.fine.b.rows"))
def c := Ledger.parseRows (include_str "data/CapFull.rows")
def a := Adm.Program.parseBlocks (include_str "data/A2.fine.full")
def w := [include_str "data/Web.core", include_str ".lake/Web.local",
  include_str ".lake/Web.R", include_str ".lake/Web.M",
  include_str ".lake/Web.W"].flatMap Ledger.parseRows

theorem sun_ok : sunflowerCut < sunflowerBits s := by native_decide
theorem cap_ok : capsetCut < capsetBits c := by native_decide
theorem adm_ok : admissibleCut < Adm.bits a := by native_decide
theorem web_ok : extendedCut < Web.bits w := by native_decide

theorem sunflower : 1.58332747855637138101253256047630 < capacity S2 :=
  Shannon.sunflower.2.2.2 s sun_ok

theorem capset : 2.24221200302626536194525780435111 < capacity C3 :=
  Shannon.capset.2.2.2 s c sun_ok cap_ok

theorem admissible_two : 1.92089221313178541298726590874643 < capacity (Ak 2) :=
  Shannon.admissible_two.2.2.2 a adm_ok

theorem capset_extended : 2.2422136590063321869 < capacity C3 :=
  Shannon.capset_conditional.2.2 s c w sun_ok cap_ok web_ok

end Shannon.Records
