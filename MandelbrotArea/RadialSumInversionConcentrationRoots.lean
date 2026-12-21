module

public import MandelbrotArea.RadialSumInversionConcentrationDistance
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

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Costs and products with repeated roots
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

namespace Concentration
variable {P₁ : Polynomial ℂ} {Z₁ : Set ℂ}

@[expose] public def cost (t : ℝ) (l : List ℂ) (z : ℂ) :=
  (l.map (fun a ↦ loss t a z)).sum

public lemma cost_bound (h : 0 < t) (S : Set ℂ) (l : List ℂ) :
    IntegrableOn (cost t l) S ∧
      (∫ z in S, cost t l z) ≤ l.length*(π*t) := by
  induction l with
  | nil =>
    rw [show cost t [] = (fun _ ↦ 0) from rfl]
    simp
  | cons a l ih =>
    have m := (loss_integrable a h).integrableOn (s:=S)
    have u : cost t (a::l) = fun z ↦ loss t a z + cost t l z := by
      funext z
      simp [cost]
    rw [u,integral_add m ih.1,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact ⟨m.add ih.1,add_le_add ih.2 (loss_bound S a h)⟩

public lemma product (l : List ℂ) (v : ℂ → ℝ) (p : ∀ a, 0 ≤ v a)
    (q : ∀ a ∈ l, v a * Real.exp (-loss t a z) ≤ ‖z-a‖^2) :
    (l.map v).prod * Real.exp (-cost t l z) ≤
      ‖(l.map (fun a ↦ z-a)).prod‖^2 := by
  induction l with
  | nil => simp [cost]
  | cons a l ih =>
    have e := ih (fun b i ↦ q b (by simp [i]))
    have b := q a (by simp)
    rw [show cost t (a::l) z = loss t a z + cost t l z from rfl,
      neg_add,Real.exp_add,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
      norm_mul,mul_pow,mul_mul_mul_comm]
    exact mul_le_mul b e (mul_nonneg
      (List.prod_nonneg (by simpa using fun a (_ : a ∈ l) ↦ p a))
      (Real.exp_pos _).le) (sq_nonneg _)

public lemma avoid (l : List ℂ) (S : Set ℂ) :
    ∀ᵐ z ∂volume.restrict S, ∀ a ∈ l, z ≠ a := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  apply measure_mono_null _ (l.toFinset.finite_toSet.measure_zero volume)
  intro z m
  by_contra y
  exact m fun a i e ↦ y (e.symm ▸ List.mem_toFinset.mpr i)
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
