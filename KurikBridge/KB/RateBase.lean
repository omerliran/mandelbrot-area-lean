module

public import MLC.QuadDiff

/-!
# Finite postcritical differentials and the parameter scale

All pole locations belong to the first N marks of the same critical orbit.
We retain both moments at infinity and the actual pairing with the velocities
of those marks. Values at the poles play no role in the identities.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Kurik.Rate

def x (c : ℂ) (i : ℕ) : ℂ := (MLC.f c)^[i] 0

def v (c : ℂ) (i : ℕ) : ℂ := deriv (fun u => x u i) c

def marks (c : ℂ) (N : ℕ) : Set ℂ := Set.range (fun i : Fin N => x c i.val)

def kernel {ι : Type} [Fintype ι] (b a : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, a i / (z - b i)

def mass (Q : ℂ → ℂ) : ℝ := ∫ z : ℂ, ‖Q z‖

def Witness (c : ℂ) (N : ℕ) (L : ℂ) (Q : ℂ → ℂ) : Prop :=
  ∃ a : Fin N → ℂ, (∑ i, a i) = 0 ∧ (∑ i, a i * x c i.val) = 0 ∧
    (∑ i, a i * v c i.val) = L ∧
    ∀ z ∉ marks c N, Q z = kernel (fun i : Fin N => x c i.val) a z

def pairScale (c : ℂ) (N : ℕ) (r : ℝ) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ N → ∀ u ∈ closedBall c r,
    ‖(x u i - x u j) / (x c i - x c j) - 1‖ ≤ (1 : ℝ) / 4

end MandelbrotArea.Kurik.Rate
