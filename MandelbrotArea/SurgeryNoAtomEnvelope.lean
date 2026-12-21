module

public import MandelbrotArea.SurgeryNoAtomLimit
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
# One area bound for a sequence of Cauchy transforms
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Envelope Renorm.Expansion Renorm.Julia
open SummableOrbit

namespace Diffuse

variable {c x y z w : ℂ} {n i j k m q : ℕ} {s t : ℤ}
  {r R A C B ε δ : ℝ} {a b u : ℤ → ℂ} {Z : ℕ → ℂ}


variable {p d : ℕ → ℂ} {v : ℕ → ℕ → ℂ}

/-- One envelope for a whole backwards sequence of quadratic differentials. -/
@[expose] public def envelope (p : ℕ → ℂ) (v : ℕ → ℕ → ℂ) (z : ℂ) : ℝ :=
  ⨆ n, ‖transform p (v n) z‖

public lemma small (h : Summable d) (u : ∀ n i, ‖v n i‖ ≤ ‖d i‖) (n : ℕ) :
    Summable (fun i ↦ ‖v n i‖) :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (u n) h.norm

public lemma major (h : Summable d) (u : ∀ n i, ‖v n i‖ ≤ ‖d i‖)
    (g : Inside c p) (e : Esc c z) (n : ℕ) :
    ‖transform p (v n) z‖ ≤ envelope p v z := by
  apply le_ciSup _ n
  refine ⟨∑' i, ‖d i / (z-p i)‖,?_⟩
  rintro _ ⟨j,rfl⟩
  have m := (terms g (small h u j) e).norm
  refine (norm_tsum_le_tsum_norm m).trans (m.tsum_le_tsum (fun i ↦ ?_) (terms g h.norm e).norm)
  rw [norm_div,norm_div]
  exact div_le_div_of_nonneg_right (u j i) (norm_nonneg _)

public lemma charge (h : Summable d) (u : ∀ n i, ‖v n i‖ ≤ ‖d i‖)
    (g : Inside c p) :
    Pays c (fun z ↦ (envelope p v z : ℂ)) (SummableOrbit.weighted p d) univ := by
  intro f an inj sm es sub
  have pos := (norm_nonneg _).trans (major h u g (es 0 (mem_ball_self one_pos)) 0)
  rw [Complex.norm_real,Real.norm_of_nonneg pos,envelope,Real.mul_iSup_of_nonneg (by positivity)]
  apply ciSup_le
  intro n
  refine (pays g (small h u n) f an inj sm es sub).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 64)
  exact (SummableOrbit.weights p (small h u n) _).tsum_le_tsum
    (fun i ↦ mul_le_mul_of_nonneg_right (u n i) ((cost_charge (p i)).nonneg _))
    (SummableOrbit.weights p h.norm _)
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
