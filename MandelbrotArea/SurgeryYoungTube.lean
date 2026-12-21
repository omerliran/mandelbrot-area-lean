module

public import MandelbrotArea.SurgeryYoungMotion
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
/-!
# Linearization on a parameter disk with initial perturbations at every time
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

@[expose] public def Test (c : ℂ) (n : ℕ) (R L K τ δ : ℝ) : Prop :=
  ∃ J, Gauge J n τ ∧ J 0 n ≤ K ∧
    Changes (firstSum c) (secondSum c) (thirdSum c) J n R L δ

public structure Tube (c : ℂ) (n : ℕ) (R L ρ : ℝ) : Prop where
  pos : 0 < R
  thickness : 0 < ρ
  thin : ρ ≤ 1/8
  tracks : ∀ a, dist a c ≤ L → ∀ i ≤ n, ‖offset c a a R i‖ ≤ ρ
  perturbed : ∀ a, dist a c ≤ L → ∀ w i j, i ≤ j → j ≤ n →
    ‖offset c a w R i‖ ≤ 2*ρ → ‖offset c a w R j‖ ≤ 1

public theorem tube (t : 0 ≤ K) (l : 0 ≤ τ) (q : 2*τ^2 < 1) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧
    ∀ {c : ℂ} {n : ℕ} {R L : ℝ}, InfiniteReturns c → 0 < R →
      Test c n R L K τ δ → Tube c n R L ρ := by
  obtain ⟨η,p,H⟩ := uniform t l q one_pos
  let ρ := min (η/2) (1/8)
  have x : 0 < ρ := by unfold ρ;positivity
  obtain ⟨δ,d,G⟩ := uniform t l q x
  refine ⟨min δ η,ρ,lt_min d p,x,?_⟩
  rintro c n R L s r ⟨J,U,v,Y⟩
  have Q {μ} (b : min δ η ≤ μ) :
      Changes (firstSum c) (secondSum c) (thirdSum c) J n R L μ :=
    ⟨Y.linear,fun i j a e ↦ (Y.forcing i j a e).trans
      (mul_le_mul_of_nonneg_right b (U.nonneg i j a e))⟩
  refine ⟨r,x,min_le_right _ _,?_,?_⟩
  · intro a u i b
    rw [dist_eq_norm] at u
    exact G U v ((Q (min_le_left ..)).field r u) (motion s r a a n)
      (Nat.zero_le _) b (by rw [start,norm_zero];exact d.le)
  intro a u w i j a₀ b o
  rw [dist_eq_norm] at u
  exact H U v ((Q (min_le_right ..)).field r u) (motion s r a w n)
    a₀ b (by linarith only [o,show ρ ≤ η/2 from min_le_left ..])
end Young

end
end MandelbrotArea.Periods.Surgery
