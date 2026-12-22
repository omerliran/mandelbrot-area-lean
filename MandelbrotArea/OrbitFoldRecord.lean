module

public import MandelbrotArea.SurgeryTurnStrict
public import MandelbrotArea.TileGrowthUncountable
public import MandelbrotArea.RimReturnPlaneSeparatorWanderingCoverage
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
# A record count bounds growth on a finite interval
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace OrbitFold
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}

@[expose] public def RecordAt (f : ℕ → ℝ) (n : ℕ) :=
  ∀ j ≤ n, f j ≤ f n

@[expose] public def records (f : ℕ → ℝ) (m n : ℕ) :=
  (Finset.Ioc m n).filter (RecordAt f)

public lemma record_le
    (h : ∀ i, f₀ (i+1) ≤ 4*f₀ i) (e : ∀ i ≤ m, f₀ i ≤ B)
    (mn : m ≤ n) :
    ∀ j ≤ n, f₀ j ≤ 4^(records f₀ m n).card * B := by
  induction n,mn using Nat.le_induction with
  | base => simpa [records] using e
  | succ n t ih =>
    have a : records f₀ m (n+1) =
        if RecordAt f₀ (n+1) then insert (n+1) (records f₀ m n) else records f₀ m n := by
      rw [records,records]
      have u : Finset.Ioc m (n+1) = insert (n+1) (Finset.Ioc m n) := by
        ext i
        simp only [Finset.mem_Ioc,Finset.mem_insert]
        omega
      rw [u,Finset.filter_insert]
    rw [a]
    split
    · next y =>
      rw [Finset.card_insert_of_notMem (by simp [records]),pow_succ',mul_assoc]
      exact fun j hj ↦ (y j hj).trans ((h n).trans
        (mul_le_mul_of_nonneg_left (ih n le_rfl) (by norm_num)))
    next y =>
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with v|v
      · exact ih j (Nat.le_of_lt_succ v)
      subst j
      unfold RecordAt at y
      push Not at y
      obtain ⟨i,w,g⟩ := y
      exact g.le.trans (ih i (Nat.le_of_lt_succ (lt_of_le_of_ne w
        (by rintro rfl;exact lt_irrefl _ g))))
end OrbitFold
end
end MandelbrotArea.Periods
