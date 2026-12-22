module

public import MandelbrotArea.SurgeryCircuitJetBill
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A one-point logarithmic jet and two disk integrals imply coverage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitJet
open Real (circleAverage)
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- No center is required as input. One logarithmic jet detects the
center and one two-return disk mean bounds its score. -/
public theorem two_returns (e : c ∉ centers) (l : 0 ≤ K)
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ R < ε ∧ ∃ n m : ℕ,
      ((m:ℝ)+1)*((m:ℝ)+3)*(∫ z in ball c R, bill c n z) <
        R^2*π*‖logarithmic (pull (critical n) c R) m‖ ∧
      (∫ z in ball c (2*R), cost c n n z) ≤ R^2*π*K) : Ample c := by
  apply CircuitRatio.coverage e one_pos l
  intro ε p
  obtain ⟨R,y,w,n,m,u,v⟩ := h ε p
  obtain ⟨a,t,b⟩ := find (fun z ↦ e ⟨n,z⟩) y u
  refine ⟨a,t.trans w,n,n,1,b,by omega,R,2*R,y,by linarith,by simpa using t.le,?_⟩
  simpa using v

public theorem by_slope (e : c ∉ centers) (l : 0 ≤ K)
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ R < ε ∧ ∃ n : ℕ,
      3*(∫ z in ball c R, bill c n z) <
        R^2*π*(R*‖deriv (critical n) c‖ / ‖critical n c‖) ∧
      (∫ z in ball c (2*R), cost c n n z) ≤ R^2*π*K) : Ample c := by
  apply two_returns e l
  intro ε p
  obtain ⟨R,y,w,n,u,v⟩ := h ε p
  refine ⟨R,y,w,n,0,?_,v⟩
  rw [first (critical_entire _ _) y]
  simpa using u
end CircuitJet

end
end MandelbrotArea.Periods.Surgery
