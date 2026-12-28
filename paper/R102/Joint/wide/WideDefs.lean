import FifthFees
namespace Article169.Wide102
def fee (i : ℕ) : ℕ :=
  [24905660,30170708,50035940,78921834,81185984,61129082,39623391,4155438,
    2268642,2268642,2,2830193,6536391,2,12452833,2].getD i 0
def part (i j : ℕ) :=
  if i = 0 then min 4 j else if i = 1 then 5 + min 3 (j-1)
  else if i = 2 then 9 + min 1 (j-2) else 11
def block (n b : ℕ) :=
  ((List.range 25).flatMap fun i =>
    ((List.range' i (25-i)).flatMap fun j =>
       if part i j = b ∧ Z18.lowerPrice i + (n-1)*Z18.lowerPrice j < 18384000 then
         (X01.enum Z18.lowerPrice (n-2) (18384000-Z18.lowerPrice i-Z18.lowerPrice j) j).map
           fun xs => i :: j :: xs
       else [])).filter fun xs => decide (18384000 ≤ (xs.map (Z18.upperPrice n)).sum)
def check (s : List ℕ) : Bool :=
  let t := A99N04.lowKey s
  let v := A99N04.eval t
  decide (v ≤ ((t.map fee).sum : ℤ))
def Checked (n b : ℕ) : Prop := (block n b).all check = true
end Article169.Wide102

