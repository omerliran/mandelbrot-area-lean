module

public import MandelbrotArea.RoundBoundMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The distinguished return cycle of the physical pieces
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {m n k u i j : ℕ} {x a z y : ℂ} {ψ φ : ℂ → ℂ}
  {δ h s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
  {S T : Layout (Fin (m+1))} {K U V D W : Set ℂ} {H F Q : ℂ → ℂ}

/-- The actual physical disk reached at the central label after one
full turn of the distinguished pullback. -/
public theorem AtStage.last_center (v : AtStage T x ψ φ s G k (m+1)) :
    T.island 0 = Windows.piece m x ψ φ s G 0 (k+1) := by
  rw [v.2,hole,Fin.val_zero]
  have t : turns m 0 (m+1) = 1 := by
    rw [turns,ite_eq_left rfl]
    rw [Nat.add_comm,Nat.add_div_right _ (Nat.succ_pos m),Nat.div_eq_of_lt (Nat.lt_succ_self m)]
  rw [t]

public theorem AtStage.base_piece (v : AtStage S x ψ φ s G k 0) (i : Fin (m+1)) :
    S.island i = Windows.piece m x ψ φ s G i.val k := by
  rw [v.2,hole,turns_zero (Nat.le_of_lt_succ i.isLt),Nat.add_zero k]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
