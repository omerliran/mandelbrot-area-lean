module

public import MandelbrotArea.AnalyticPiecePointed
public import MandelbrotArea.FiniteExteriorBasic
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
# Exact obstacles at each stage of a physical block
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open MandelbrotArea.Periods.Parapuzzle MandelbrotArea.Periods.Renorm.Coverage.Surface Polynomial
open scoped ComplexConjugate unitInterval
variable {m n k j i : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {r s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- At any stage up to eight turns, use exactly the finite primary holes
of the physical block. All centers follow the critical orbit once. -/
public theorem Block.hole_system (a : Block r b m n x ψ φ s G k) {u : ℕ}
    (q : u ≤ 8*(m+1)) :
    ∃ D : Holes (Fin (m+1)), D.exterior = (holes m x ψ φ s G k u)ᶜ ∧
      (∀ i, D.hole i = hole m x ψ φ s G k u i.val) ∧
      (∀ i, D.chart i 0 = (quad x)^[i.val] 0) := by
  obtain ⟨D,f,g⟩ := a.legs.holes a.frame a.slice
    (fun i => k + turns m i.val u) (fun _ => 0)
    (fun i => by
      have := a.depth
      have := turns_bound (Nat.le_of_lt_succ i.isLt) q
      omega)
  refine ⟨D,?_,f,by simpa only [zero_mul,zero_add] using g⟩
  unfold Holes.exterior holes
  apply congrArg (fun S : Set ℂ => Sᶜ)
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i.val,Nat.le_of_lt_succ i.isLt,by rw [f] at h; exact h⟩
  · rintro ⟨l,p,h⟩
    exact ⟨⟨l,Nat.lt_succ_of_le p⟩,by rw [f]; exact h⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
