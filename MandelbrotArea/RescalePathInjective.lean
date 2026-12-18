module

public import MandelbrotArea.RescaleControlled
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
# Injectivity at the endpoint of any sufficiently thick path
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

open Contraction.Carve
variable {η ι σ α β γ D H M : ℝ}

public lemma Crossing.end_mem (u : Crossing S δ a x) (h : x ≠ a) : x ∈ S :=
  (u (fun y ↦ y = a ∨ y ∈ S) (Or.inl rfl)
    (fun _ _ _ v _ _ ↦ Or.inr v)).resolve_left h

public theorem connected_inj (K : ℝ) (q : 0 < ε) (t : Real.exp 10 ≤ A) :
    ∃ α : ℝ, 0 < α ∧ ∀ {f : ℂ → ℂ} {S : Set ℂ} {a x : ℂ} {b d : ℝ},
      AnalyticOnNhd ℂ f univ → 0 < b → 0 < d → x ≠ a →
      (∀ z ∈ S, dist z a ≤ K*d) → Crossing S (step * (ε*d)) a x →
      Control f a (ε*d) b A →
      (∀ z ∈ S, ∀ y ∈ closedBall z (ε*d), Floor f y (ε*d) b A) →
      InjOn f (ball x (α*d)) := by
  obtain ⟨B,h,j⟩ := connected K q t
  have a' := one_pos.trans_le (large_one (t.trans h))
  have o : 0 ≤ distortion B := by unfold distortion;positivity
  refine ⟨step*ε/(2*(distortion B+1)),by have := step_pos; positivity,?_⟩
  intro f S a x b d l m v e w u p g
  have r := mul_pos q v
  have X := j l m v w u p g
  have Y (y) (b' : y ∈ closedBall x (ε*d)) := (g x (u.end_mem e) y b').raise m r h
  have k := lower (large_one (t.trans h)) r m X (Y _ (mem_closedBall_self r.le))
  have D : 0 < ‖deriv f x‖ := pos_of_mul_pos_right (m.trans_le k) (by positivity)
  rw [div_mul_eq_mul_div,mul_assoc]
  exact small_inj l o (mul_pos step_pos r) D
    (fun _ y ↦ slope_upper l (t.trans h) r m X Y (mem_ball.mp y).le)

public theorem tube_inj (k : 1 ≤ K) (e : 0 < η) (a : η ≤ 1)
    (o : 0 < ι) (q : ι ≤ 1) (p : 1 ≤ A) :
    ∃ α : ℝ, 0 < α ∧ ∀ {c w : ℂ} {n : ℕ} {d : ℝ},
      NoShort c (n+1) → 0 < d → ClearDisk c n (ι*d) → Low c A (n+1) →
      w ≠ c → (∀ δ : ℝ, 0 < δ → Crossing (Tube c {y | Earlier c n y} K η d) (δ*d) c w) →
      InjOn ((quad c)^[n]) (ball w (α*d)) := by
  have u : η/2 ≤ 1 := by linarith only [a]
  obtain ⟨T,b,h⟩ := uniform_floor (by linarith only [k] : 1 ≤ K+1) (half_pos e) u o q p
  obtain ⟨α,r,j⟩ := connected_inj K (half_pos e) b
  refine ⟨α,r,?_⟩
  intro c w n d s m f H E U
  have i := norm_pos_iff.mpr (s.weaken (Nat.le_succ n)).nonzero
  have y := U _ (mul_pos step_pos (half_pos e))
  rw [mul_assoc] at y
  have t := j (regular c n) (mul_pos m i) m E (fun _ g ↦ g.1) y
    (initial m u (large_one b)) (fun _ g _ t ↦ h s m f H (expand_tube m a g t))
  exact fun _ v _ l g ↦ t v l (congrArg (· - critical n c) g)

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
