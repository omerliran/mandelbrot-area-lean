module

public import MandelbrotArea.SurgeryEarlySpeed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Uniform collapse of the terminal phase by transport from the early regime
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

/-- Uniform control of all transported parameter speeds. We start at
most N+1 steps earlier, where the dynamic escape argument already
gives a small derivative or the initial phase is the parameter itself. -/
public theorem transported (u : InfiniteReturns c) (b : 1 ≤ B)
    (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (f : ℂ → ℂ), diskAt f c n B →
      MapsTo f (ball 0 1) (ball c η) → ∀ j ≤ n,
      ∀ w, ‖w‖ ≤ s → ‖tail n j (f w) * deriv (phase j f) w‖ ≤ ε := by
  have a := zero_lt_one.trans_le b
  let L := ε/(2*B)
  have l : 0 < L := by unfold L; positivity
  obtain ⟨η,N,q,h⟩ := early_speed u b p d l
  obtain ⟨δ,v,y⟩ := param_speed d (show 0 < L/((N:ℝ)+1) by positivity)
  refine ⟨min η δ,lt_min q v,fun n f t r j m w x ↦ ?_⟩
  have g := y c f t.1 (r.mono_right (ball_subset_ball (min_le_right _ _))) w x
  have k := (le_div_iff₀' (by positivity : 0 < (N:ℝ)+1)).mp g
  let i := j - (N+1)
  have z : ‖deriv (phase i f) w‖ ≤ L := by
    by_cases h₀ : i = 0
    · rw [h₀]
      change ‖deriv f w‖ ≤ L
      exact (le_mul_of_one_le_left (norm_nonneg _)
        (show 1 ≤ (N:ℝ)+1 by simp)).trans k
    exact h n f t (r.mono_right (ball_subset_ball (min_le_left _ _))) i
      (by unfold i at *; omega) w x
  have C : (j:ℝ)-i ≤ (N:ℝ)+1 := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show j ≤ N+1+i by unfold i; omega)
  apply (t.speed (x.trans_lt d) (Nat.sub_le j (N+1)) m).trans
  calc
    _ ≤ B * (L+L) := mul_le_mul_of_nonneg_left (add_le_add z
      ((mul_le_mul_of_nonneg_right C (norm_nonneg _)).trans k)) a.le
    _ = ε := by unfold L; field_simp; ring

/-- Uniform smallness at the final point, independent of the length of
the orbit on which all derivative tails are bounded. -/
public theorem terminal (u : InfiniteReturns c) (b : 1 ≤ B)
    (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (f : ℂ → ℂ), diskAt f c n B →
      MapsTo f (ball 0 1) (ball c η) →
      ∀ w, ‖w‖ ≤ s → dist (critical n (f w)) (critical n c) < ε := by
  obtain ⟨η,q,h⟩ := transported u b p d e
  refine ⟨η,q,fun n f t r w x ↦ ?_⟩
  have a (z) (v : z ∈ closedBall (0:ℂ) s) : DifferentiableAt ℂ (phase n f) z :=
    (phase_analytic (t.analytic z (closedBall_subset_ball d v)) n).differentiableAt
  have m (z) (v : z ∈ closedBall (0:ℂ) s) : ‖deriv (phase n f) z‖ ≤ ε := by
    simpa only [tail,Nat.sub_self,product,one_mul] using
      h n f t r n le_rfl z (mem_closedBall_zero_iff.mp v)
  have j := (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le a m
    (mem_closedBall_self p) (mem_closedBall_zero_iff.mpr x)
  simp only [phase,t.2.2.1,sub_zero] at j
  rw [dist_eq_norm]
  exact j.trans_lt (mul_lt_of_lt_one_right e (x.trans_lt d))

end
end MandelbrotArea.Periods.Surgery
