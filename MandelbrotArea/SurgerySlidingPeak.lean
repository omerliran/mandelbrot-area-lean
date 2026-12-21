module

public import MandelbrotArea.SurgerySlidingOptimal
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
# Comparison with the worst prefix at each window length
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


open Spectrum
namespace Obstruction.Sliding
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

@[expose] public def peak (c : ℂ) (m : ℕ) :=
  ⨆ n : ℕ, windows c m n / m / Renorm.weights c n

public lemma bound_peak (s : InfiniteReturns c) (g : 0 < m) :
    BddAbove (Set.range fun n ↦ windows c m n / m / Renorm.weights c n) := by
  refine ⟨1,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [div_le_one (weights_pos c n),div_le_iff₀ (by exact_mod_cast g : (0:ℝ)<m),
    ← formula s,mul_comm]
  refine (block_cost s _ _ _).trans ?_
  simp only [costSum,Pi.one_apply,norm_one,one_mul,Renorm.weights,le_refl]

public lemma peak_feasible (s : InfiniteReturns c) (g : 0 < m) :
    peak c m ∈ feasible c := by
  refine ⟨trialMean c m,limited_trial s m,fun n ↦ ?_⟩
  rw [trial_cost s g,← div_le_iff₀ (weights_pos c n)]
  exact le_csSup (bound_peak s g) ⟨n,rfl⟩

public theorem peak_bound (s : InfiniteReturns c) (g : 0 < m)
    (v : ∀ i, ‖a i‖ ≤ R) (h : ∀ n, defect c a n ≤ B * Renorm.weights c n) :
    peak c m ≤ B + 2*R/m := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨n,rfl⟩
  have p : (0:ℝ) < m := by exact_mod_cast g
  rw [div_le_iff₀ (weights_pos c n),div_le_iff₀ p,← formula s]
  refine (upper s a n m).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (h n) p.le)
    (mul_le_mul_of_nonneg_left (bound_mean c v n) (show (0:ℝ) ≤ 2 by norm_num))).trans_eq ?_)
  field_simp
end Obstruction.Sliding
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
