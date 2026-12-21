module

public import MandelbrotArea.RadialSumInversionEndpoints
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
# Strict positivity away from the zero area case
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

public lemma circle (c : ℂ) :
    c ∈ Metric.sphere (-1:ℂ) ((Real.sqrt (weight c))⁻¹/4) := by
  rw [Metric.mem_sphere,dist_eq_norm,sub_neg_eq_add,weight,Real.sqrt_sq
    (by positivity),inv_inv,scale,norm_mul,Complex.norm_ofNat]
  ring

public lemma few_roots {p : Polynomial ℝ} (h : p ≠ 0) :
    ∀ᵐ c : ℂ ∂volume, p.eval (weight c) ≠ 0 := by
  let R := {x : ℝ | p.IsRoot x}
  have u : R.Finite := Polynomial.finite_setOfPred_isRoot h
  let : Fintype R := u.fintype
  let T (j : R) := Metric.sphere (-1:ℂ) ((Real.sqrt j.val)⁻¹/4)
  have a : volume (⋃ j, T j) = 0 :=
    measure_iUnion_null fun j ↦ Measure.addHaar_sphere volume _ _
  rw [ae_iff]
  apply measure_mono_null _ a
  intro c q
  exact mem_iUnion.mpr ⟨⟨weight c,Polynomial.IsRoot.def.mpr (not_ne_iff.mp q)⟩,circle c⟩

public lemma positive_form (h : Region E) (d : volume E ≠ 0)
    {p : Polynomial ℝ} (t : p ≠ 0) (k : ℕ)
    (i : IntegrableOn (fun c ↦ weight c^k*(p.eval (weight c))^2) E) :
    0 < ∫ c in E, weight c^k*(p.eval (weight c))^2 := by
  have z : 0 ≤ᵐ[volume.restrict E] (fun c ↦ weight c^k*(p.eval (weight c))^2) :=
    Eventually.of_forall fun c ↦ mul_nonneg (power_nonneg _ c) (sq_nonneg _)
  apply lt_of_le_of_ne (integral_nonneg_of_ae z)
  intro j
  have r := (integral_eq_zero_iff_of_nonneg_ae z i).mp j.symm
  have q : ∀ᵐ c : ℂ ∂volume.restrict E, False := by
    filter_upwards [ae_restrict_mem h.measurable,r,ae_restrict_of_ae (few_roots t)] with c a b e
    have f : 0 < weight c := lt_of_lt_of_le (by norm_num) (h.bounds a).1
    exact (mul_pos (pow_pos f k) (sq_pos_of_ne_zero e)).ne' b
  rw [ae_iff] at q
  exact d (by simpa using q)
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
