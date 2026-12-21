module

public import MandelbrotArea.RadialSumInversionDomain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A regular chart for the exterior after inversion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}



variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}
namespace Moments
variable {l : ℕ} {w₀ : ℝ}
namespace Inversion
open Passage
variable {E Y₀ : Set ℂ} {u v₁ : ℂ → ℂ} {J P₀ : ℝ}

@[expose] public def outer (z : ℂ) := z/(4*(pray 2 z+z))

public lemma flip_eq (p : z ≠ 0) : outer z = flip (param z) := by
  rw [outer,show 4*(pray 2 z+z) = z*scale (param z) by
    rw [scale,param];field_simp,div_eq_mul_inv,mul_inv,← mul_assoc,
      mul_inv_cancel₀ p,one_mul,flip]

public lemma param_image : param '' punctured = MandelbrotArea.Mᶜ := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ h ↦
    exterior h.2 (mem_ball_zero_iff.mp h.1)) ?_
  intro c h
  rw [M_eq_multibrot,multibrot_eq_pray] at h
  obtain ⟨w,p,rfl⟩ := h
  change 1 < ‖w‖ at p
  refine ⟨w⁻¹,⟨mem_ball_zero_iff.mpr ?_,inv_ne_zero
    (norm_pos_iff.mp (one_pos.trans p))⟩,?_⟩
  · rw [norm_inv];exact inv_lt_one_of_one_lt₀ p
  rw [param,inv_inv]

public lemma phase (h : z ∈ punctured) : z⁻¹ ∈ norm_Ioi 1 := by
  change 1 < ‖z⁻¹‖
  rw [norm_inv,one_lt_inv₀ (norm_pos_iff.mpr h.2)]
  exact mem_ball_zero_iff.mp h.1

public lemma param_inj : InjOn param punctured := by
  intro z p w q e
  apply inv_injective
  apply pray_inj (d:=2) (phase p) (phase q)
  simpa only [inv_inv,param] using e

public lemma param_analytic : AnalyticOnNhd ℂ param punctured :=
  fun z h ↦ (analyticAt_id.inv h.2).mul (pray_analyticOnNhd z h.1)

public lemma outer_analytic : AnalyticOnNhd ℂ outer (ball 0 1) := by
  intro z h
  apply analyticAt_id.div (analyticAt_const.mul ((pray_analyticOnNhd z h).add analyticAt_id))
  by_cases v : z = 0
  · simp [v]
  have a : param z ∈ disk.valᶜ :=
    fun j ↦ exterior v (mem_ball_zero_iff.mp h) (all_subset (disk_in j))
  change 4*(pray 2 z+z) ≠ 0
  rw [show 4*(pray 2 z+z) = z*scale (param z) by rw [scale,param];field_simp]
  exact mul_ne_zero v (nonzero a)
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
