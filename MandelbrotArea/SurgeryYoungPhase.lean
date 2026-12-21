module

public import MandelbrotArea.SurgeryYoungTube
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

/-!
# Lifting an arbitrary intermediate phase point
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

public lemma lift (a z : ℂ) (i : ℕ) : ∃ w, (quad a)^[i] w = z := by
  have h : Surjective (quad a) := by
    intro y
    obtain ⟨v,p⟩ := IsAlgClosed.exists_pow_nat_eq (y-a) (by decide : 0 < (2:ℕ))
    exact ⟨v,by rw [quad,p,sub_add_cancel]⟩
  exact h.iterate i z

public lemma offset_bound (s : InfiniteReturns c) (p : 0 < R) :
    ‖offset c a w R i‖ ≤ ε ↔
      ‖(quad a)^[i] w - Shadow.line c a i‖ ≤ ε*(R*‖dyn c i‖) := by
  rw [offset,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le,
    div_le_iff₀ (mul_pos p (norm_pos_iff.mpr (s.nonzero i)))]

public lemma Tube.track (T : Tube c n R L ρ) (s : InfiniteReturns c)
    (d : dist a c ≤ L) (b : i ≤ n) :
    ‖critical i a - Shadow.line c a i‖ ≤ ρ*(R*‖dyn c i‖) := by
  rw [critical_eq]
  exact (offset_bound s T.pos).mp (T.tracks a d i b)

public lemma Tube.move (T : Tube c n R L ρ) (s : InfiniteReturns c)
    (d : dist a c ≤ L) (b : i ≤ n)
    (x : dist z (critical i a) ≤ ρ*(R*‖dyn c i‖)) :
    ‖(quad a)^[n-i] z - Shadow.line c a n‖ ≤ R*‖dyn c n‖ := by
  obtain ⟨w,rfl⟩ := lift a z i
  have e := T.track s d b
  rw [← dist_eq_norm] at e
  have F : ‖offset c a w R i‖ ≤ 2*ρ := by
    rw [offset_bound s T.pos,← dist_eq_norm]
    linarith only [e,x,dist_triangle ((quad a)^[i] w) (critical i a) (Shadow.line c a i)]
  have f := (offset_bound s T.pos).mp (T.perturbed a d w i n b le_rfl F)
  rw [one_mul] at f
  rwa [← iterate_add_apply,Nat.sub_add_cancel b]
end Young

end
end MandelbrotArea.Periods.Surgery
