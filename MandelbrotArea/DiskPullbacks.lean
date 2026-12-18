module

public import MandelbrotArea.FreeCharts
public import MandelbrotArea.ReverseGrowth
public import MandelbrotArea.FiniteBoundary
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Comparing derivatives of two unramified pullbacks

An empty target disk permits a choice of inverse for every preimage
of its center. The reverse Koebe estimate transports a derivative
bound to any point of the inner half of the disk.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Expansion
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}

@[expose] public def misses (c y : ℂ) (R : ℝ) :=
  ∀ i, critical i c ∉ ball y R

public structure Pullback (c y : ℂ) (n : ℕ) (R : ℝ) (g : ℂ → ℂ) : Prop where
  pos : 0 < R
  ana : AnalyticOnNhd ℂ g disk
  solves : ∀ w ∈ disk, (quad c)^[n] (g w) = y + (R:ℂ)*w

public theorem pullback (p : 0 < R) (m : misses c y R) (e : (quad c)^[n] x = y) :
    ∃ g, Pullback c y n R g ∧ g 0 = x := by
  let f := fun w : ℂ ↦ y + (R:ℂ)*w
  have a : AnalyticOnNhd ℂ f disk := fun _ _ ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have o (i) (_ : i < n) : critical i c ∉ f '' disk := by
    rintro ⟨w,v,t⟩
    apply m i
    rw [← t,mem_ball,dist_eq_norm]
    unfold f
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp v)
  obtain ⟨b,d,u,s⟩ := ReturnJet.regular_lift a o le_rfl
    (show (quad c)^[n] x = f 0 by simp [f,e])
  exact ⟨b,⟨p,d,s⟩,u⟩

namespace Pullback
variable (h : Pullback c y n R g)
include h

public lemma inj : InjOn g disk := by
  intro a ha b hb e
  have v := (h.solves a ha).symm
  rw [e,h.solves b hb] at v
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.pos.ne') (add_left_cancel v)

public lemma slope (m : z ∈ disk) : ‖mulAt c (g z) n‖ * ‖deriv g z‖ = R := by
  have d := (state c (g z) n).2.comp z (h.ana _ m).differentiableAt.hasDerivAt
  have t := ((hasDerivAt_id' z).const_mul (R:ℂ)).const_add y
  have v := congrArg norm (d.unique (t.congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds m] with w hw using h.solves _ hw)))
  rwa [norm_mul,mul_one,Complex.norm_real,Real.norm_of_nonneg h.pos.le] at v

public lemma locate (l : dist v y ≤ R/2) :
    ∃ z ∈ disk, (quad c)^[n] (g z) = v ∧ ‖mulAt c (g z) n‖ ≤ 16 * ‖mulAt c (g 0) n‖ := by
  let z := (v-y)/(R:ℂ)
  have p := h.pos
  have b : ‖z‖ ≤ 1/2 := by
    unfold z
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p,← dist_eq_norm]
    linarith
  have w : z ∈ disk := mem_ball_zero_iff.mpr (by linarith)
  refine ⟨z,w,?_,?_⟩
  · rw [h.solves _ w]
    unfold z
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel]
  have a := (Univalent.reverse_growth h.ana h.inj (mem_ball_zero_iff.mp w)).2
  have d : ‖deriv g 0‖ ≤ 16 * ‖deriv g z‖ := by
    linarith [mul_le_mul_of_nonneg_right b (norm_nonneg (deriv g 0))]
  have o : 0 < ‖deriv g 0‖ := pos_of_mul_pos_right
    ((h.slope Charts.center_mem).symm ▸ p) (norm_nonneg _)
  apply le_of_mul_le_mul_right _ o
  refine (mul_le_mul_of_nonneg_left d (norm_nonneg _)).trans ?_
  rw [mul_left_comm, h.slope w,mul_assoc,h.slope Charts.center_mem]

end Pullback

public theorem compare (p : 0 < R) (m : misses c y R) (l : dist v y ≤ R/2)
    (e : (quad c)^[n] x = y) :
    ∃ u, (quad c)^[n] u = v ∧ ‖mulAt c u n‖ ≤ 16 * ‖mulAt c x n‖ := by
  obtain ⟨g,h,rfl⟩ := pullback p m e
  obtain ⟨z,_,a,b⟩ := h.locate l
  exact ⟨g z,a,b⟩

end
end MandelbrotArea.Periods.Renorm.Expansion
