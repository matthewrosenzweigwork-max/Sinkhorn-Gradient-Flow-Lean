module
public import SinkhornGradientFlow.Independent.NineData
public import SinkhornGradientFlow.Independent.CubatureCertificate

/-! # Kernel checks of the integer identities of Lemma 5.8 (`lem:nine`, manuscript line 7000) -/

@[expose] public section
namespace SGF.Nine
open SGF.Trig (allNodes nsum)

def Row.at (r : Row) (j : ℕ) : ℤ := r.m.getD j 0

/-- value at the class `c = (ξ, η, ζ)` of the character of a row -/
def sig (c : List ℕ) (r : Row) : ℤ := (-1) ^ (r.x * c.getD 0 0 + r.y * c.getD 1 0 + r.z * c.getD 2 0)

def sgn1 (n : ℕ) : ℤ := (-1) ^ n

/-- `b = e₄ - e₅` (indices from zero: `3, 4`) -/
def bv (j : ℕ) : ℤ := if j = 3 then 1 else if j = 4 then -1 else 0

/-- `c = e₆ - e₇` -/
def cv (j : ℕ) : ℤ := if j = 5 then 1 else if j = 6 then -1 else 0

/-- the displacement `ξ a + η b + ζ c` -/
def tau (c : List ℕ) (j : ℕ) : ℤ :=
  (if j = 8 then sgn1 (c.getD 0 0) else 0) + sgn1 (c.getD 1 0) * bv j + sgn1 (c.getD 2 0) * cv j

def dot (c : List ℕ) (r : Row) : ℤ := nsum 9 fun i => r.at i * tau c i

def lsum (f : Row → ℤ) : ℤ := (rows.map f).sum

def diag0 (i j : ℕ) : ℤ := if i = j then (if i < 7 then 32 else if i = 7 then 64 else 0) else 0

def diag1 (i j : ℕ) : ℤ := if i = 8 ∧ j = 8 then 320 else 0

def checkLow (c : List ℕ) : Bool :=
  ((List.range 9).all fun j =>
    let X := sgn1 (c.getD 1 0) * bv j + sgn1 (c.getD 2 0) * cv j
    (lsum (fun r => sig c r * r.b0 * r.at j) + 2 * X == 0)
    && (lsum (fun r => sig c r * r.b1 * r.at j) - 20 * X == 0))
  && (lsum (fun r => sig c r * r.a0) == 0) && (lsum (fun r => sig c r * r.a1) == 0)

def checkHess0 (c : List ℕ) (i : ℕ) : Bool :=
  (List.range 9).all fun j =>
    lsum (fun r => sig c r * (r.b0 * dot c r + r.a0) * (r.at i * r.at j))
      + 4 * (bv i * bv j + cv i * cv j) == diag0 i j

def checkHess1 (c : List ℕ) (i : ℕ) : Bool :=
  (List.range 9).all fun j =>
    lsum (fun r => sig c r * (r.b1 * dot c r + r.a1) * (r.at i * r.at j))
      - 40 * (bv i * bv j + cv i * cv j) == diag1 i j

def checkRow (r : Row) : Bool :=
  (r.m.length == 9)
  && ((List.range 9).all fun i => (r.at i - (r.x * (if i < 3 ∨ i = 8 then 1 else 0)
      + r.y * (if i = 3 ∨ i = 4 then 1 else 0) + r.z * (if i = 5 ∨ i = 6 then 1 else 0)
      + r.κ * (if i < 8 then 1 else 0))) % 2 == 0)
  && (r.m.sum % 2 == 0) && ((r.m.sum / 2 - (r.y + r.z)) % 2 == 0)
  && decide (nsum 9 (fun i => r.at i ^ 2) ≤ 6)
  && (if (r.x + r.y + r.z) % 2 = 1 then r.a0 == 0 && r.a1 == 0 else r.b0 == 0 && r.b1 == 0)

def checkCert (x y z j : ℕ) : Bool :=
  let l := cert x y z j
  (l.length == rows.length)
  && ((List.range 9).all fun j' =>
    (List.zipWith (fun c r => c * r.at j') l rows).sum == if j' = j then certD else 0)
  && ((List.zipWith (fun c r => decide (c = 0 ∨ (r.x = x ∧ r.y = y ∧ r.z = z))) l rows).all id)

lemma rows_ok : ∀ r ∈ rows, checkRow r = true := by decide +kernel

lemma low_ok : ∀ c ∈ allNodes 3, checkLow c = true := by decide +kernel

lemma cert_ok : ∀ j ∈ List.range 9, checkCert 1 0 0 j = true ∧ checkCert 0 1 0 j = true
    ∧ checkCert 0 0 1 j = true ∧ checkCert 1 1 1 j = true := by decide +kernel

lemma even_ok : ∀ c ∈ allNodes 3, (c.getD 0 0 + c.getD 1 0 + c.getD 2 0) % 2 = 0 →
    ∃ r ∈ rows, r.x = c.getD 0 0 ∧ r.y = c.getD 1 0 ∧ r.z = c.getD 2 0 := by decide +kernel

end SGF.Nine
