module

public import MandelbrotArea.AnalyticPieceBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind
public import Ray.Analytic.Log
public import Ray.Analytic.Analytic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MandelbrotArea.SquaringChart
public import MandelbrotArea.DiskLift

/-!
# Closed analytic disks with prescribed postcritical marks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open MandelbrotArea.Periods.Parapuzzle MandelbrotArea.Periods.Renorm.Coverage.Surface Polynomial
open scoped ComplexConjugate unitInterval
variable {m n k j i : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {r s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- Each leg maps a closed coordinate piece to a closed analytic disk.
The chart can send zero to the indicated postcritical point. -/
public theorem Legs.pointed (v : Legs m x ψ φ G) (h : Weak b m n x ψ φ) (w : Slice b s)
    (p : i ≤ m) {l : ℕ} (q : l+1+j ≤ n) :
    ∃ C, ClosedChart C (piece m x ψ φ s G i j) ∧ C 0 = (quad x)^[l*(m+1)+i] 0 := by
  obtain ⟨C,t⟩ := h.coords_closed (j := j) w (by omega)
  have u : coords m x ψ φ s j ⊆ disk := inter_subset_left
  have a := v.chart i p
  exact (t.compose isOpen_ball u a.analytic a.bij.injOn).recenter (v.orbit h w p q)

/-- The depths and the marked turns can be chosen independently at
each residue, subject only to the itinerary length. -/
public theorem Legs.holes (v : Legs m x ψ φ G) (h : Weak b m n x ψ φ) (w : Slice b s)
    (J L : Fin (m+1) → ℕ) (q : ∀ i, L i + 1 + J i ≤ n) :
    ∃ D : Holes (Fin (m+1)),
      (∀ i, D.hole i = piece m x ψ φ s G i.val (J i)) ∧
      (∀ i, D.chart i 0 = (quad x)^[(L i)*(m+1)+i.val] 0) := by
  choose C a y using fun i => v.pointed h w (Nat.le_of_lt_succ i.isLt) (q i)
  obtain ⟨D,u,r⟩ := charts_to_holes C _ a (by
    intro i l ne
    have e : i.val ≠ l.val := fun b => ne (Fin.ext b)
    rcases lt_or_gt_of_ne e with t | t
    · exact v.piece_disjoint h.base t (Nat.le_of_lt_succ l.isLt) _ _ _
    · exact (v.piece_disjoint h.base t (Nat.le_of_lt_succ i.isLt) _ _ _).symm)
  rw [← u] at y
  exact ⟨D,congrFun r,y⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
