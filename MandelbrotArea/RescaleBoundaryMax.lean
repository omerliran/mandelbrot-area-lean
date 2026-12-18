module

public import MandelbrotArea.RescaleWeight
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# The maximizer lies on one of two boundaries
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

public lemma max_edge (a₀ : AnalyticOnNhd ℂ f univ) (k₀ : c ∈ small f c)
    (p₀ : ∀ {z}, z ∈ small f c → 0 < ‖deriv f z‖)
    (d : Obstacle c (small f c) step g n) (H : ℝ) :
    ∃ z ∈ small f c, score f g c H c ≤ score f g c H z ∧
      (dist z c = 1 ∨ ‖deriv f z‖ = 1) := by
  have a : ContinuousOn (score f g c H) (small f c) := by
    have t := a₀.mono (subset_univ (small f c))
    have u := t.deriv.continuousOn.norm.log (fun z i ↦ (p₀ i).ne')
    have v := (d.ana.mono (subset_univ (small f c))).continuousOn.norm.log
      (fun z i ↦ (norm_pos_iff.mpr (d.off z i)).ne')
    exact ((u.neg.sub (continuousOn_const.mul v)).add
      ((continuous_id.dist continuous_const).continuousOn.pow 2)).sub
        (t.continuousOn.norm.pow 2)
  obtain ⟨z,k,r⟩ := (compact a₀).exists_isMaxOn ⟨c,k₀⟩ a
  refine ⟨z,k,r k₀,?_⟩
  by_contra! e
  have b := lt_of_le_of_ne (mem_closedBall.mp k.1) e.1
  have w := lt_of_le_of_ne (show ‖deriv f z‖ ≤ 1 from k.2) e.2
  have p : small f c ∈ 𝓝 z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr b),
      (a₀ _ (mem_univ z)).deriv.continuousAt.norm.eventually
        (gt_mem_nhds w)] with u v t
    exact ⟨ball_subset_closedBall v,le_of_lt t⟩
  exact interior (a₀ z (mem_univ _)) w (norm_pos_iff.mp (p₀ k))
    (d.ana z (mem_univ _)) (d.off z k) (r.isLocalMax p)

/-- A lower bound for the derivative can deteriorate linearly in
the size of the holomorphic function. -/
public structure Normalized (f : ℂ → ℂ) (c : ℂ) (A : ℝ) : Prop where
  large : 10 ≤ A
  ana : AnalyticOnNhd ℂ f univ
  value : ‖f c‖ ≤ 1
  initial : ‖deriv f c‖ ≤ Real.exp (-A)
  product : ∀ z ∈ closedBall c 1, Real.exp (-5*A) ≤ ‖deriv f z‖ * (1+‖f z‖)

namespace Normalized
variable (h : Normalized f c A)
include h

public lemma center : c ∈ small f c :=
  ⟨mem_closedBall_self zero_le_one,h.initial.trans
    (Real.exp_le_one_iff.mpr (by linarith only [h.large]))⟩

public lemma pos (v : z ∈ small f c) : 0 < ‖deriv f z‖ :=
  pos_of_mul_pos_left ((Real.exp_pos _).trans_le (h.product z v.1)) (by positivity)

public lemma max (d : Obstacle c (small f c) step g n) (H : ℝ) :
    ∃ z ∈ small f c, score f g c H c ≤ score f g c H z ∧
      (dist z c = 1 ∨ ‖deriv f z‖ = 1) :=
  max_edge h.ana h.center (fun i ↦ h.pos i) d H

end Normalized

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
