module

public import MandelbrotArea.OrbitFoldImprove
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
# Uniform subexponential growth along every orbit segment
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

public lemma small_power (l : 1 < L) (k : ℕ) : ∃ v : ℝ, 1 < v ∧ v^k < L := by
  have q : Continuous (fun x : ℝ ↦ x^k) := continuous_id.pow _
  exact (q.continuousAt.eventually (gt_mem_nhds
    (by simpa using l : (fun x : ℝ ↦ x^k) 1 < L))).exists_gt

public theorem ceilings (s : InfiniteReturns c) (d : 0 < δ) (z : Tail c k δ) (l : 1 < L) :
    Ceiling c L := by
  obtain ⟨v,w,b⟩ := small_power l (2*(k+1)+2)
  have V := zero_lt_one.trans w
  have W := one_lt_pow₀ w (by decide : 2 ≠ 0)
  have T (n : ℕ) (e : Ceiling c (L*v^n)) : Ceiling c L := by
    induction n with
    | zero => simpa using e
    | succ n ih =>
      apply ih
      let a := L*v^n/v
      have A : v*(v^2)^(k+1) ≤ a := by
        apply (le_div_iff₀ V).2
        calc
          _ = v^(2*(k+1)+2) := by rw [pow_add v,pow_mul];ring
          _ ≤ _ := b.le.trans (le_mul_of_one_le_right (zero_lt_one.trans l).le (one_le_pow₀ w.le))
      have X : a*v^2=L*v^(n+1) := by unfold a;rw [pow_succ];field_simp;ring
      have U : a*v=L*v^n := div_mul_cancel₀ _ V.ne'
      rw [← X] at e
      rw [← U]
      exact improve s d z W w A e
  obtain ⟨n,q⟩ := pow_unbounded_of_one_lt (4/L) w
  exact T n (initial s ((div_lt_iff₀' (zero_lt_one.trans l)).mp q).le)
end OrbitFold
end
end MandelbrotArea.Periods
