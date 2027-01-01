module

public import Shannon.Fold

@[expose] public section

/-!
# Evaluating a row of the quadrature rule at once

Pack the twenty samples as residues of a single integer. Each
projector is checked directly at every modulus. The bound at
radius 3/2 guarantees that the *full sums* are recovered exactly.
-/

namespace Shannon.TernaryCorner.CRT
open Finset Quad Factors Fold

def modulus (i : Node) := (2^928 + 2*i.1.val + (if i.2 then 1 else 0)) * 9699690 + 1
def M := ∏ i, modulus i

/-- Inverses of M / m modulo m, for m ranging over the twenty moduli. -/
def inverse : Half → Bool → ℕ :=
  ![(fun t => if t then
       0x740671f9a16d4b9381b19b498ae2cc52d6432a0e89963d286e285f40d5af6fdcb4af7b1179eec77e706ed188c3b22191866b25343f7ca3b046dc581ff4184f229f488102d9a0055f496ac09a7a5c4307f2f4ed5f78e979e4795d7ab89907f0b3f1481ede8e3a04bf7c602a865258bed7703b275f7c31b
     else
       0xaa0833a35d4b61be6bbf4e7a88b2087a3e3a20c7c6434d09a945a83fddd97f8571d76fa2c7d1517fbc3cdf30f6b767f401f2873a67bca9eea005404927631bdcec91f82b11b08de0dcc52392f607013aa8b891f9177516654927358251e5a741266cf3e21f869dcb396f200936e37aa632df3aa4a77e7),
    (fun t => if t then
       0x5e0412e94468d39e9d05af85081d608e8581edcdad168b28ad1e107faf70a6dba0731856928a29459e5582ae3c2905618c7cb2348572b1f243b37448e3db6a988eff7c473b1dbe1ae6f4dc477a60e16f579e04cf631c8e78954f71d88a00efdb302d8f91024115fa7f71139ab452a07c90e33d8bbf6106
     else
       0x226148fe519d9aec025fdd0fd2af5cc6b7668cbdeaf14c0e22794881b297ae798f9c832a017a08aca6ba3bf2a5292b098104043ceec71eec28e4c0f16ebd85e5a1334d85cd97826161acd7fa7a42115600e66dfa93fc53ebcd735e5182e669ee416ff265475abe25b3e214f076eb2e20661a938314e869),
    (fun t => if t then
       0x369c2b3de9641db8be0f42b21569ce6c1a4cf88de66ed8c80c353be97dd0191411dc85936053d492c640bfda2129d42c44007a3db4062fcba8d9543d8b37f8eabf0d1b064e85f234d1141892b5afad8928b0b4e2cfcf87eaabe18940970e19bc956c8f5ea12018cacc090ab16fe136f9e74a36a4fd42c1
     else
       0x29b9cbc70ffa28484b5c74500ec1d79f4bbb7e041d8f057f71caeaecc806ba334b57b670c559198a2b97da8e4cc6865e725592e52cd54e6e41515503ca4d0b1c124b56e43ed373755bacce038cd0c319c654708c124a075ff5151b51ec6dd19a71a175c5ac3b5fbf0626ef61e7beb89d835727e8f1b4d5),
    (fun t => if t then
       0x4b345cb5ff8575d942717a9d6524077019f07f5aad6bc8466818d5ac50801e29cdcaa64a41c42b5e4f17df8f1553143b805bec3ce96a474149dde163e3efe8b5ad351aaac227af8b3e57b38376c2b1d17a02eff1eab88c50b296c320b90ec0ca8c5aed098ade3a81dde2d58c6cf6108408ee0fbe4c26d3
     else
       0x63b55df21ef2943e7ab80ce6aa543d7f2f7582f93ebcb2b42c5ddf54e6143209e28a48dd12a6f517a200b0f273b01d1b378dc3f8750b436e36c251dc9ceb3f949b95288a63a558a6b8a74860290f72b52af0787053d77b2a34026971b1b40fca33865c62be22d55d4049fbd760f731ad34ca2963970dc2),
    (fun t => if t then
       0x4bc90f3629fca37dd17626b769b3265edd7500d143b90c62a29716218049bc59b5ae82bf216e711c031ae42f227f8699257f995100ae945d19d5232db098f0939a4fdf10380025c0bf8fbce91d1cf9d82ea7d3a05471ca60596b970b6aab1ea6bf8cce7b1d4bd76a519623e3751ccc6e1341297f2dff12
     else
       0xafb99012d16f8ebc955ccde44842dfe7b341aebf0dc9c5c6d7526692ec8d2cc7e9bfc5222fc82790b1b8599de6365fe836cb010a0e8bb840041650c64d1cd69e33a0af5b4c221002a0df1e6514d81130cc138e27c2731f5a5ebc3472a48e650556030501e887d631cf92a7a485ee949b90a9b174f5c77),
    (fun t => if t then
       0x7fb1ecf3ddb5bc3859b013ef37a6d15e125a647b0d924bead7f41675a2b35e3745481a519576da84beb33f448a81deba26e3a038f491e80e74b855805ba0d6269fe5671385242b5d2bc1fb5e1e73a91fb58da55f5683e573f087041eebc431dc428dd7bd10bb2c4d73d56962e2b8a4e0acb561812f601b
     else
       0x42a0c39c1f81dc8166203d8cdc30feb67ab1e158b1da7e76581b70bdda03cec255844fb13e55c5cb15983ac685d6c3a17619aa108df067aa92f2feb6434ea9105bb908b05bf389a084c8569e2f9402f08e4d61f7a4f3ad1176f5efee018bb8e600eb3b0f308dbc051aabcb8f8850065c14880420a202a),
    (fun t => if t then
       0x2c6af703a3fcd3cfc8227587fc2cc78e2fe8a54c879180c217ac011c0e943f62468cb635dd461931fbf121979d984ee87e62b7acff405ae9f43a24ab9826768bade11170af4daf8c95af06cd0b0a0593103b32d0b27465768bd18e0db23c66ea3e39e486e8ed11474dd50da0683a5859fd6e61596754f6
     else
       0x30f7e0fb8563f23077b66b363a672e1145827725650afb7533bd9849e2edc14f9af3762b45ecf1e6c0c14cb10a5f23902915fb31b45ecedd40b88de63c6895cbf767938fde9210aa7fb96e41580d8d246620c0189071f0b15857b7fca59605485033337c80613f00cb68468c28b01ce65a501db4b68c90),
    (fun t => if t then
       0xb7660976d0d60c6df93442ab65512c5d7bfd15141e61a90511cbc0e5b61785dd3794fa52e7386ab7cab5a8d96ba44aee956234b463819768643ddca7a8ddf0eac9596126c45d5193f4bbc279668d301b04342714a5a800224083e0d3dd2f3c46c5ad3563a13343f00e687a1a08d58ad4f04acff69ca6e
     else
       0x661c288fffe266ce960cca2b68d3fe3c74319ff2b257ede1a7671dbe966735cd3fa05407e82ae2b52464c82b7b960f91fc299846cade306a5ab2f215a2c2178f7356fac33e6024c416533eaffbccd937172a85207b76ff702780fbacb5a9174097d1ec40c18380bcf5fbab38523942bdab7a01241acf19),
    (fun t => if t then
       0x7e90473f3188caaa595cc20c8ae44f8a5271eae2339da402980186b869c411d6e9f1ed5ea19da6761c69cf98643ea3092a905ca8d4098518da05c3b423e757bc9460cb6ea94f43dbaf279be977de0d6a95f1e46117ad2ed51a2ab5261c831d21502c7457c8886ace9ebd25f1005e0d8a3002d87e94f775
     else
       0x226ba8b2f0064a83ee1b1ec79942d3dd6685701b95c4444078c8808c1555d800771bbdb05c0eef70bad2a48fb45a375e9349ea3c1aa198d91b47cd6b3f290b80640e6ed33f7dd66fc4cb868b66e172d55197b63747ebc867bf29cce0f0d22334cb2f9e92c9f475dfd55d1e8a5fd23a0ba7bc6e0ac7c2d5),
    (fun t => if t then
       0x1d9db503516536c7f281713902a2b24d02c425522eee04835e05b3611118fad5364312217e4c6d7e86210c903bc8a36ceb1de939967e74a5e573283c9680138573404a651f44a5dbe097ed219a9763bd8994df739fea88b2e73adccea9f24e712c1230ded32698b02f3589487a903b065f19eb61132b8a
     else
       0x25446908231669180ddd9c9802df865f29a8b8d6c6428e2fc3bb2ca73703a6675295f0c0a361b95bbd11cf589a82f010e978ea4791a4cb411868b49849f341368dd3d5ead32237fb3fcbbed7388bca541046ae6b5902bac81f577a2f2c4186ae46638b00b0abdd049744e10bf764dbcc316ebd332744f)]

def projector (i : Node) := M / modulus i * inverse i.1 i.2

theorem divides (i) : modulus i ∣ M := dvd_prod_of_mem modulus (mem_univ _)
theorem wide : ∀ i, 300 * den < modulus i := by decide +kernel
theorem separates : ∀ i j, projector i % modulus j = if i = j then 1 else 0 := by
  decide +kernel

def both (f : Node → ℕ) (i : Half) := Nat.add (f (i,true)) (f (i,false))
def across (f : Node → ℕ) :=
  Nat.add (Nat.add (Nat.add (both f 0) (both f 1)) (Nat.add (both f 2) (both f 3)))
    (Nat.add (Nat.add (both f 4) (both f 5))
      (Nat.add (Nat.add (both f 6) (both f 7)) (Nat.add (both f 8) (both f 9))))

theorem across_eq (f) : across f = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp only [Half,Fin.sum_univ_succ,Fintype.sum_bool,across,both,Nat.add_eq,
    Finset.univ_eq_empty,sum_empty,add_zero,add_assoc]
  rfl

def pack (f : Node → ℕ) :=
  across fun i => Nat.mul (projector i) (f i)

theorem pack_eq (f) (j) : pack f ≡ f j [MOD modulus j] := by
  unfold pack
  rw [across_eq]
  have t (i) : projector i ≡ (if i = j then 1 else 0) [MOD modulus j] := by
    have l : 1 < modulus j := lt_trans (by decide : 1 < 300*den) (wide j)
    rw [Nat.ModEq,separates,Nat.mod_eq_of_lt (by split <;> omega)]
  simpa [Nat.mul_eq] using sum_mod univ (fun i => (t i).mul (Nat.ModEq.refl (f i)))

/-- Pack the sixth powers before summing over a menu. -/
structure Batch where
  B : Sample → J → ℕ → ℕ
  C : Sample → ℕ → ℕ
  A : Sample → ℕ → ℕ

def Batch.values (l : Batch) (d : Table) (p : Sample) := make d (l.B p) (l.C p) (l.A p)

def gather (d : Table) (l : Batch) (x : Node) : Factors ℕ where
  B j r := pack fun i => l.B (some (x,i)) j r
  C r := pack fun i => l.C (some (x,i)) r
  Z r := run (memo (fun a => pack fun i => l.A (some (x,i)) a))
    (Table.start (d.rangeOf r)) (Table.count (d.rangeOf r))

theorem gather_eq (d : Table) (l : Batch) (x y : Node) :
    Same (modulus y) (gather d l x) (l.values d (some (x,y))) := by
  constructor
  · intro a r
    simp only [gather,Batch.values,make]
    exact pack_eq (fun i => l.B (some (x,i)) a r) y
  · intro r
    simp only [gather,Batch.values,make]
    exact pack_eq (fun i => l.C (some (x,i)) r) y
  · intro r
    simp only [gather,Batch.values,make,memo_eq,run_eq]
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_mod
    intro a
    exact pack_eq (fun i => l.A (some (x,i)) (Table.start (d.rangeOf r) + a.val)) y

def raw (d : Table) (l : Batch) (x y : Node) : ℤ :=
  let z := totals M d (gather d l x)
  num (z.1 % modulus y) (z.2 % modulus y)

theorem raw_eq {V : Point → Factors ℝ} {b : Batch} {d : Table}
    (h : Good V (b.values d)) (a : Factors.Small d (b.values d none)) (x y : Node) :
    (raw d b x y : ℝ) / den =
      eval ((b.values d (some (x,y))).first d) ((b.values d (some (x,y))).second d) := by
  have bound : (b.values d none).first d < modulus y ∧ (b.values d none).second d < modulus y := by
    have t := lt_of_le_of_lt a (wide y)
    norm_num [top,scale] at t
    omega
  obtain ⟨u,v⟩ := (gather_eq d b x y).totals_eq (divides y) d
  rw [Nat.ModEq,Nat.mod_eq_of_lt ((h.main d).le (x,y) |>.trans_lt bound.1)] at u
  rw [Nat.ModEq,Nat.mod_eq_of_lt ((h.penalty d).le (x,y) |>.trans_lt bound.2)] at v
  simp only [raw,eval,u,v]

end Shannon.TernaryCorner.CRT
