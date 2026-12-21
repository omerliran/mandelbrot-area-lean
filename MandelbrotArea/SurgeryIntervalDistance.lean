module

public import MandelbrotArea.SurgeryIntervalCoherent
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
# High-period distance products forced by the failure of approximation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Attachment

public theorem density (s : InfiniteReturns c) (a : ¬ Coherent c)
    (R : ℝ) (e : 0 < ε) :
    ∃ L > 0, ∀ q ≥ L, ∀ U V, Level c q U V → ∀ t : ℂ, IsPrimitiveRoot t q →
      ((exceptions c t q R).card : ℝ) ≤ q * ε := by
  obtain ⟨L,l,g⟩ := decay s a (show 0 < ε * (Real.exp (-R))^2 by positivity)
  refine ⟨L,l,?_⟩
  intro q i U V v t b
  apply le_of_mul_le_mul_right _ (show 0 < (Real.exp (-R))^2 by positivity)
  rw [mul_assoc (q:ℝ)]
  calc
    _ = ∑ _k ∈ exceptions c t q R, (Real.exp (-R))^2 := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ k ∈ exceptions c t q R, ‖response c (t^k)‖^2 := by
      refine Finset.sum_le_sum fun k u ↦ ?_
      have h : ‖t^k‖ = 1 := by rw [norm_pow,b.norm'_eq_one v.pos.ne',one_pow]
      have p : (t^k)^q = 1 := by rw [pow_right_comm,b.pow_eq_one,one_pow]
      rw [response_value s v h p]
      exact pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (neg_le_neg (Finset.mem_filter.mp u).2)) _
    _ ≤ ∑ k ∈ Finset.range q, ‖response c (t^k)‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
    _ ≤ _ := g q i U V v t b

public theorem high_periods (s : InfiniteReturns c) (a : ¬ Coherent c)
    (m : ℕ) (R : ℝ) (e : 0 < ε) :
    ∃ L > 0, ∀ q ≥ L, ∀ U V, Level c q U V → ∀ t : ℂ, IsPrimitiveRoot t q →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ q * ε ∧
      ∀ᶠ N in atTop, ∀ k ∈ Finset.range q, k ∉ E →
        R < ∑ j ∈ Finset.range N, Attachment.row c (t^k) (m+j) := by
  obtain ⟨A,u⟩ := head_bound (repelling s) m
  obtain ⟨L,l,f⟩ := Blocks.density s a (R+A) e
  refine ⟨L,l,?_⟩
  intro q i U V v t b
  refine ⟨exceptions c t q (R+A), f q i U V v t b, (Finset.eventually_all _).mpr ?_⟩
  intro k r
  by_cases j : k ∈ exceptions c t q (R+A)
  · exact Eventually.of_forall fun _ v ↦ (v j).elim
  have y : R+A < Attachment.potential c (t^k) := lt_of_not_ge fun z ↦ j (Finset.mem_filter.mpr ⟨r,z⟩)
  have B : ‖t^k‖ = 1 := by rw [norm_pow,b.norm'_eq_one v.pos.ne',one_pow]
  have H : (t^k)^q = 1 := by rw [pow_right_comm,b.pow_eq_one,one_pow]
  exact (late s v B H (u _ B.le) y).mono fun _ g _ ↦ g
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
