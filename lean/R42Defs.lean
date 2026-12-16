import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Pi

noncomputable section

namespace R42

abbrev Axis := Fin 3
abbrev Site (k : ℕ) := Fin k
abbrev Index (k : ℕ) := Site k → Axis
abbrev Tensor (k : ℕ) := Index k → ℝ
abbrev LocalVec := Axis → ℝ

variable {k : ℕ}

def angle (n j : ℕ) : ℝ := 2 * Real.pi * (j : ℝ) / (n : ℝ)

def secant (n : ℕ) : ℝ := (Real.cos (Real.pi / (n : ℝ)))⁻¹

def vertex (n : ℕ) (j : Fin n) : LocalVec := fun a =>
  if a = 0 then 1
  else if a = 1 then Real.sqrt (secant n) * Real.cos (angle n j.val)
  else Real.sqrt (secant n) * Real.sin (angle n j.val)

def pureTensor (n : Site k → ℕ) (j : (i : Site k) → Fin (n i)) : Tensor k :=
  fun a => ∏ i : Site k, vertex (n i) (j i) (a i)

def P (n : Site k → ℕ) : Set (Tensor k) := Set.range (pureTensor n)

-- Coefficients of an arbitrary positive linear functional, no upper bound.
def isEffect (n : ℕ) (e : LocalVec) : Prop :=
  ∀ j : Fin n, 0 ≤ ∑ a : Axis, e a * vertex n j a

def evalProduct (e : Site k → LocalVec) (x : Tensor k) : ℝ :=
  ∑ a : Index k, x a * ∏ i : Site k, e i (a i)

def X (n : Site k → ℕ) : Set (Tensor k) :=
  {x | x (fun _ => 0) = 1 ∧
    ∀ e : Site k → LocalVec, (∀ i, isEffect (n i) (e i)) → 0 ≤ evalProduct e x}

-- A Pi type's default norm would be the sup norm.
def sqEuclidean (x : Tensor k) : ℝ := ∑ a : Index k, (x a) ^ 2

def radiusSq (n : Site k → ℕ) : ℝ := ∏ i : Site k, (1 + secant (n i))

-- Row a, column b of diag(1, Rot(2πt/n) * diag(1, sign)).
def localEntry (n : ℕ) (t : Fin n) (flip : Bool) (a b : Axis) : ℝ :=
  let c := Real.cos (angle n t.val)
  let s := Real.sin (angle n t.val)
  let sign : ℝ := if flip then -1 else 1
  if a = 0 then (if b = 0 then 1 else 0)
  else if b = 0 then 0
  else if a = 1 then (if b = 1 then c else -sign * s)
  else (if b = 1 then s else sign * c)

-- Output site i reads input site perm i. State the equality on EVERY tensor.
def hasLocalForm (n : Site k → ℕ) (g : Tensor k ≃ₗ[ℝ] Tensor k) : Prop :=
  ∃ (perm : Equiv.Perm (Site k)) (turn : (i : Site k) → Fin (n i))
      (flip : Site k → Bool),
    (∀ i, n (perm i) = n i) ∧
    ∀ (x : Tensor k) (a : Index k),
      g x a = ∑ b : Index k, x b *
        ∏ i : Site k, localEntry (n i) (turn i) (flip i) (a i) (b (perm i))

end R42
