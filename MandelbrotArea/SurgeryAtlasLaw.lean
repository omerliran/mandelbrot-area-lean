module

public import MandelbrotArea.SurgeryAtlasBase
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

import Ray.Misc.Complex

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A quartic perturbation with a uniform time disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AtlasMotion
open Real (circleAverage)
open Perturbation Hybrid
open Susceptibility.Phase.Blocks.KernelModulus
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
/-- Time on the unit disk. This scale keeps the error within one eighth
on the full radius-128 bidisk used by the all-period construction. -/
@[expose] public def quarticFamily (e : ℂ) (p : ℂ × ℂ) :=
  p.2+p.1+(e/131072)*p.2^2

public lemma base : quadratic (quarticFamily 0) := by
  intro s
  ext z
  simp [act,quarticFamily,quad]

public theorem small : Deformation quarticFamily := by
  refine ⟨fun e p ↦ ⟨?_,?_⟩,?_⟩
  · intro a _ b _
    exact (analyticAt_snd.add analyticAt_fst).add (analyticAt_const.mul (analyticAt_snd.pow 2))
  · intro a _ b v
    rw [show quarticFamily e (a,b)-b-a = e/131072*b^2 by unfold quarticFamily; ring,
      norm_mul,norm_div,norm_pow]
    have t : ‖(131072:ℂ)‖ = (131072:ℝ) := by norm_num
    rw [t]
    exact (mul_le_mul (div_le_div_of_nonneg_right p (by norm_num : (0:ℝ)≤131072))
      (pow_le_pow_left₀ (norm_nonneg _) v 2) (sq_nonneg _) (by positivity)).trans_eq (by norm_num)
  intro e _ a _ b _
  have t : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ p.2.2) (e,a,b) :=
    analyticAt_snd.comp analyticAt_snd
  exact (t.add (analyticAt_fst.comp analyticAt_snd)).add (analyticAt_fst.div_const.mul (t.pow 2))

public theorem explicit_map (c y t : ℂ) :
    act (quarticFamily (131072*t)) y = changeMap c (fun z ↦ (z-c)^2) t y := by
  ext z
  unfold act quarticFamily changeMap quad
  dsimp only
  ring

public theorem atlas : Nonempty (Atlas quarticFamily) := small.atlas base
end AtlasMotion

end
end MandelbrotArea.Periods.Surgery
