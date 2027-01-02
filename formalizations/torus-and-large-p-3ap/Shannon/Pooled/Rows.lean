module

public import Shannon.Pooled.Certificate

@[expose] public section

/-!
# Pooled test parameters

The interval endpoints are in thousandths. Height and width are in
ten-thousandths. The last column counts the test letters.
-/

namespace Shannon.Probe.Pooled
noncomputable section

def piece (a b h w : ℚ) (k : ℕ) : Segment := ⟨a/1000,b/1000,h/10000,w/10000,k⟩

def pieces := [
  piece 44 60 10400 14500 7,
  piece 60 73 10200 13900 6,
  piece 73 86 10400 14400 5,
  piece 86 108 10400 14800 4,
  piece 108 140 10400 15400 3,
  piece 140 152 10900 17800 2,
  piece 152 160 11018 52500 1,
  piece 160 163 11066 51349 1,
  piece 163 166 11092 50240 1,
  piece 166 169 11119 49171 1,
  piece 169 173 11150 47803 1,
  piece 173 178 11191 46179 1,
  piece 178 181 11228 45248 1,
  piece 181 184 11256 44347 1,
  piece 184 187 11285 43475 1,
  piece 187 190 11314 42631 1,
  piece 190 194 11348 41546 1,
  piece 194 199 11393 40251 1,
  piece 199 206 11454 38543 1,
  piece 206 216 11544 36296 1,
  piece 216 230 11675 33478 1,
  piece 230 251 11881 29840 1]

def covers (r : ℚ) : List Segment → ℚ → Bool
  | [], x => decide (r < x)
  | S::L,x => decide (S.a ≤ x) && S.check && covers r L S.b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma checked : covers (1/4) pieces (44/1000) = true := by decide +kernel

end
end Shannon.Probe.Pooled
