module

public import MandelbrotArea.SurgeryIsolatedGrid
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
# A finite set of offsets for every aperture and every scale
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace Isolated
open MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public lemma finite_directions (B : ℝ) :
    ∃ D : Finset (ℤ × ℤ), ∀ z : ℂ, ‖z‖ ≤ B → ∃ w ∈ D, dist z (point w) < 1/2 := by
  let U (w : ℤ × ℤ) := ball (point w) (1/2)
  have v : closedBall (0:ℂ) B ⊆ ⋃ w, U w := fun z _ ↦
    mem_iUnion.mpr ⟨grid z 1,mem_ball.mpr ((grid_close z).trans_lt (by norm_num))⟩
  obtain ⟨D,u⟩ := (isCompact_closedBall _ _).elim_finite_subcover U (fun _ ↦ isOpen_ball) v
  refine ⟨D,fun z j ↦ ?_⟩
  obtain ⟨w,k,t⟩ := mem_iUnion₂.mp (u (mem_closedBall_zero_iff.mpr j))
  exact ⟨w,k,mem_ball.mp t⟩

public theorem fixed_grid (B : ℝ) :
    ∃ D : Finset (ℤ × ℤ), ∀ (c a : ℂ) (R : ℝ), 0 < R → dist c a ≤ B*R →
      ∃ w ∈ D, dist (place c R w) a ≤ R/2 := by
  obtain ⟨D,u⟩ := finite_directions (B+1)
  refine ⟨D,fun c a R p h ↦ ?_⟩
  let z := (a-snap c R)/(R:ℂ)
  have v : ‖z‖ ≤ B+1 := by
    rw [show ‖z‖ = dist a (snap c R)/R by
      rw [dist_eq_norm]; unfold z; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le]]
    rw [div_le_iff₀ p]
    linarith [snap_close c p,dist_triangle_left a (snap c R) c]
  obtain ⟨w,k,t⟩ := u z v
  refine ⟨w,k,?_⟩
  rw [dist_comm,dist_eq_norm,
    show a-place c R w = (R:ℂ)*(z-point w) by
      unfold place z; have : (R:ℂ) ≠ 0 := by exact_mod_cast p.ne'
      field_simp; ring,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le,← dist_eq_norm]
  linarith [mul_lt_mul_of_pos_left t p]
end Isolated

end
end MandelbrotArea.Periods.Surgery
