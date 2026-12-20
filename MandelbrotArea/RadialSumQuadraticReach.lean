module

public import MandelbrotArea.RadialSumQuadraticTransitionRoom
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

/-!
# Uniform control on a disk connected to the root
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

/-- A closed disk together with the radius from its center to the
attachment point. -/
@[expose] public def reach (r : ℝ) : Set ℂ :=
  closedBall 0 r ∪ Complex.ofReal '' Icc (0:ℝ) 1

public lemma reach_root (r : ℝ) : 1 ∈ reach r :=
  Or.inr ⟨1,right_mem_Icc.mpr zero_le_one,Complex.ofReal_one⟩

public lemma reach_connected (a : 0 ≤ r) : IsPreconnected (reach r) :=
  (convex_closedBall _ _).isPreconnected.union 0 (mem_closedBall_self a)
    ⟨0,left_mem_Icc.mpr zero_le_one,Complex.ofReal_zero⟩
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn)

public lemma reach_cases (p : r < 1) (e : z ∈ reach r) :
    z = 1 ∨ (z ∈ ball (0:ℂ) 1 ∧ (‖z‖ ≤ r ∨ ‖1-z‖ = 1-‖z‖)) := by
  rcases e with e|⟨a,⟨l,u⟩,rfl⟩
  · exact Or.inr ⟨closedBall_subset_ball p e,Or.inl (mem_closedBall_zero_iff.mp e)⟩
  rcases u.eq_or_lt with h|h
  · exact Or.inl (by rw [h,Complex.ofReal_one])
  right
  rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg l]
  exact ⟨h,Or.inr (by rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr u)])⟩

public theorem reach_transition (h : Contact U V v.val (orderOf v.val) R)
    (a : 0 ≤ r) (p : r < 1) (e : z ∈ reach r) :
    ‖transition v R z‖ ≤ 4/(1-r) := by
  have b := sub_pos.mpr p
  rcases reach_cases p e with rfl|⟨u,l⟩
  · simp only [transition,h.attachment,sub_self,mul_zero,zero_div,norm_zero]
    positivity
  rw [le_div_iff₀ b]
  have q := transition_bound h u
  rcases l with l|l
  · have w := norm_sub_le (1:ℂ) z
    rw [norm_one] at w
    linarith only [q,w,l,p,mul_le_mul_of_nonneg_right l (norm_nonneg (transition v R z))]
  rw [l,mul_comm (2:ℝ)] at q
  have G := le_of_mul_le_mul_left q (sub_pos.mpr (mem_ball_zero_iff.mp u))
  linarith only [G,mul_nonneg a (norm_nonneg (transition v R z))]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
