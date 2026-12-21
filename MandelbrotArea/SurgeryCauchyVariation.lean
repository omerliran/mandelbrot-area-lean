module

public import MandelbrotArea.SurgeryCauchyFrequency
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
# Joint control of different kernel tests with the optimal constant
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Obstruction MandelbrotArea.Univalent
namespace ExteriorKernel
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- The same estimate controls one independent test on each return class. -/
public lemma variation {L : Dual} (v : Invariant c δ L) (p : 0 < δ)
    (q : ℕ) (a : ℕ → ℕ → ℂ) (g : ∀ i, ‖a (i%q) i‖ ≤ 1) :
    δ * (∑ j ∈ Finset.range q, ‖L (fiber q j (a j))‖) ≤ 1 := by
  let x := fun j ↦ direction (L (fiber q j (a j)))
  let b := ∑ j ∈ Finset.range q, x j • fiber q j (a j)
  have u : ∀ i, ‖b i‖ ≤ 1 := by
    intro i
    simp only [b,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,fiber,mul_ite,mul_zero,
      Finset.sum_ite_eq]
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (direction_norm _)).trans (g i)
    · simp
  have h := v.dominated zero_le_one (Eventually.of_forall (bound_mean c u))
  simp only [b,map_sum,map_smul,smul_eq_mul,x,direction_eq] at h
  rwa [← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),le_div_iff₀ p,mul_comm] at h

public theorem sharp (s : InfiniteReturns c)
    (z : ℕ → ℕ → ℂ) (b : ℕ → ℂ)
    (g : ∀ i, ‖z (i%q) i‖ ≤ 1)
    (h : ∀ {δ : ℝ} {N S} {L : Dual}, 0 < δ → Witness c δ N S → Realizes c N S L →
      ∀ j < q, L (fiber q j (z j)) = b j) :
    optimalCost c * (∑ j ∈ Finset.range q, ‖b j‖) ≤ 1 := by
  rcases (optimal_range c).1.eq_or_lt with e|e
  · rw [← e,zero_mul]; exact zero_le_one
  obtain ⟨N,S,L,y,l,i⟩ := Sharp.attaining s e
  rw [← Finset.sum_congr (s₁:=Finset.range q) rfl
    (fun j m ↦ congrArg norm (h (half_pos e) y.base l j (Finset.mem_range.mp m)))]
  exact variation i e q z g
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
