module

public import MandelbrotArea.OrbitFoldLate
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
# Two record times force a near collision before squaring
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

/-- The two near-opposites occur at the same depth before two record
times. The lag and that depth are bounded independently of the age N. -/
public theorem Control.forced (ctl : Control c k δ B a u v R)
    (e : ¬ Ceiling c (a*v)) :
    ∃ p H₀ : ℕ, ∀ N : ℕ, ∃ i j l m : ℕ, N ≤ j ∧ 0 < l ∧ l ≤ p ∧ m < H₀ ∧
      RecordAt (score c a i) (j+(m+1)) ∧ RecordAt (score c a i) (j+(m+1)+l) ∧
      dist (critical (i+j+1) c) (critical (i+j+1+l) c)*(u^(k+1))^m ≤ R ∧
      ‖critical (i+j) c+critical (i+j+l) c‖ < δ*‖critical (i+j) c‖^k := by
  obtain ⟨p,W⟩ := late ctl.returns ctl.base ctl.loss e ctl.radius
  obtain ⟨H₀,D⟩ := ctl.mature p
  refine ⟨p,H₀,fun N ↦ ?_⟩
  obtain ⟨i,n,l,T,lp,lq,A,F,d⟩ := W (N+H₀)
  have J : ¬Safe c k δ u R (i+(n-H₀)) H₀ l := by
    intro B'
    have E := D i (n-H₀) l lp lq
    rw [Nat.sub_add_cancel (by omega : H₀ ≤ n)] at E
    exact not_le_of_gt (E A B') d
  unfold Safe at J
  push Not at J
  obtain ⟨j,m,h,w,J⟩ := J
  refine ⟨i,n-H₀+j,l,m,by omega,lp,lq,by omega,?_⟩
  rw [show n-H₀+j+(m+1)=n by omega,← Nat.add_assoc i (n-H₀) j]
  exact ⟨A,F,w,J⟩
end OrbitFold
end
end MandelbrotArea.Periods
