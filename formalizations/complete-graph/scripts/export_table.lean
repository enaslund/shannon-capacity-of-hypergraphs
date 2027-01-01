module

import CompleteGraph.PreciseTable
meta import CompleteGraph.PreciseTable

/-! Reproduce bounds.csv with lake env lean --run scripts/export_table.lean. -/
open Shannon.Complete

private def display (places value : ℕ) : String :=
  let den := 10^places
  let digits := toString (den + value % den)
  s!"{value / den}.{digits.drop 1}"

/-- In the same order as Ladder.lines. -/
private def names : Array String := #[
  "P2441", "P2535", "P2548", "P2575", "P2580", "P2600", "P2620", "P2625", "P2629",
  "P2633", "P2638", "P2640", "P2663", "P2700", "P2746", "P2790", "P2800", "P2827",
  "P2858", "P2885", "P2900", "P2908", "P2935", "P3000", "P3100"]

private def method (n : ℕ) : String := Id.run do
  if n < 10 then return "Clifford"
  if n < 26 then return "columns"
  let names := ["At26", "At60", "At150", "At450", "At2400", "Mixed", "Tail"]
  let mut price := cubeDigits n
  let mut label := "cube"
  for (f, name) in Trial.Table.Explicit.options.zip names do
    let y := f.improve n price
    if y < price then
      label := name
      price := y
  return label

public def main : IO Unit := do
  IO.println "n,strict_lower,strict_upper,profile,depth,upper_method"
  for n in [4:513] do
    let step := if n == 4 then "return," else
      let move := Ladder.moves.getD (n-5) ⟨0,0,0,0⟩
      s!"{names[move.index]!},{move.depth}"
    IO.println s!"{n},{display 15 (preciseDigits n)},{display 15 (upperDigits n)},{step},{method n}"
