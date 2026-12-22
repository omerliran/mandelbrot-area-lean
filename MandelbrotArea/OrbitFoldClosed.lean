module

public import MandelbrotArea.OrbitFoldCoverage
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

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Uniform derivative estimates on the closed postcritical set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace OrbitFold
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}

public theorem on_closure (s : InfiniteReturns c) (z : Tail c k δ) (d : 0 < δ)
    (l : 1 < L) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ m : ℕ, ∀ x ∈ orbitSet c, ‖deriv ((quad c)^[m]) x‖ ≤ B*L^m := by
  obtain ⟨B,b,H⟩ := ceilings s d z l
  have h := zero_lt_one.trans_le b
  have p := zero_lt_one.trans l
  refine ⟨B,b,fun m ↦ ?_⟩
  have D : Continuous (deriv ((quad c)^[m])) :=
    continuous_iff_continuousAt.mpr fun x ↦ (iterate_entire c m _ (mem_univ _)).deriv.continuousAt
  suffices orbitSet c ⊆ {x | ‖deriv ((quad c)^[m]) x‖ ≤ B*L^m} from fun _ u ↦ this u
  apply closure_minimal _ (isClosed_le D.norm continuous_const)
  rintro _ ⟨i,rfl⟩
  change ‖deriv ((quad c)^[m]) (point c 0 i)‖ ≤ B*L^m
  cases i with
  | zero =>
    change ‖deriv ((quad c)^[m]) 0‖ ≤ B*L^m
    cases m with
    | zero => simpa using b
    | succ m =>
      rw [iterate_succ,deriv_comp _ (state _ _ _).2.differentiableAt
        (quad_deriv _ _).differentiableAt,(quad_deriv _ _).deriv,
        mul_zero,mul_zero,norm_zero]
      positivity
  | succ i =>
    have e : point c 0 (i+1) = critical i c := by
      rw [point,critical_eq,iterate_succ_apply];simp [quad]
    rw [e]
    have F := H i m
    rw [Nat.add_comm,dyn_add,norm_mul] at F
    exact le_of_mul_le_mul_right F (norm_pos_iff.mpr (s.nonzero i))
end OrbitFold
end
end MandelbrotArea.Periods
