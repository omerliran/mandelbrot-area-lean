module

public import MandelbrotArea.OrbitFoldBackward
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
# A common positive return distance for finitely many lags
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

public lemma start_mem (c : ℂ) (i : ℕ) : critical i c ∈ orbitSet c := by
  apply subset_closure
  refine ⟨i+1,?_⟩
  rw [point,critical_eq,iterate_succ_apply]
  simp [quad]

public lemma shift (c : ℂ) (i l : ℕ) :
    point c (critical i c) l = critical (i+l) c := by
  rw [point,critical_eq,critical_eq,Nat.add_comm i,iterate_add_apply]

public lemma gap (s : InfiniteReturns c) (p : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i l : ℕ, 0 < l → l ≤ p →
      ε ≤ dist (critical i c) (critical (i+l) c) := by
  induction p with
  | zero => exact ⟨1,zero_lt_one,fun i l hl t ↦ False.elim ((not_le_of_gt hl) t)⟩
  | succ p ih =>
    obtain ⟨ε,e,t⟩ := ih
    obtain ⟨x,u,b⟩ := (orbitSet_compact s).exists_isMinOn
      ⟨_,start_mem c 0⟩ (continuous_id.dist (cont_point c (p+1))).continuousOn
    refine ⟨min ε (dist x (point c x (p+1))),lt_min e
      (dist_pos.mpr (no_periodic s u (Nat.succ_pos p)).symm),fun i l d a ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le a with f|f
    · exact (min_le_left _ _).trans (t i l d (Nat.le_of_lt_succ f))
    subst l
    rw [← shift]
    exact (min_le_right _ _).trans (b (start_mem c i))
end OrbitFold
end
end MandelbrotArea.Periods
