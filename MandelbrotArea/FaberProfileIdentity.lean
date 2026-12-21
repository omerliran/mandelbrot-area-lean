module

public import MandelbrotArea.FaberProfileAbel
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Ray.Multibrot.Tail
/-!
# The general area pairing for a finite principal part
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

public lemma Expansion.signal_limit (h : Expansion P B d)
    (p : Monotone ρ) (q : ∀ n, ρ n < 1) (b : Tendsto ρ atTop (𝓝 1)) :
    Tendsto (fun n ↦ (signal P d (ρ n)).re) atTop (𝓝 (-mass P)) := by
  obtain ⟨F,E⟩ := transport h.entire h.entire
  have T := disk_integral p q b F
  rw [E,pair_self] at T
  have w := (((b.ofReal.pow 2).pow d).mul T).div_const (2*(π:ℂ))
  have G : (↑(1:ℝ)^2)^d * (-(2*↑(∫ z in MandelbrotArea.M, density P z))) /
      (2*(π:ℂ)) = ((-mass P:ℝ):ℂ) := by
    rw [mass]
    push_cast
    simp only [one_pow,one_mul]
    field_simp
  rw [G] at w
  simpa only [Function.comp_def,Complex.ofReal_re,signal] using
    (Complex.continuous_re.tendsto _).comp w

/-- The area pairing for a Laurent expansion with any finite principal part.
The summation is over all coefficients of the regularized function. -/
public theorem Expansion.identity (h : Expansion P B d) :
    HasSum (work B d) (-mass P) := by
  obtain ⟨ρ,p,q,b⟩ := exists_seq_strictMono_tendsto' (show (1:ℝ)/2 < 1 by norm_num)
  apply abel (d:=d) (ρ:=fun n ↦ (ρ n)^2) _ _ _ (fun n ↦ h.radial (q n).1.le (q n).2)
    (h.signal_limit p.monotone (fun n ↦ (q n).2) b)
  · intro i a
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast a)) (sq_nonneg _)
  · intro n
    exact ⟨sq_nonneg _,pow_le_one₀ (by linarith [(q n).1]) (q n).2.le⟩
  simpa only [one_pow] using b.pow 2
end Profile
end
end MandelbrotArea.Faber
