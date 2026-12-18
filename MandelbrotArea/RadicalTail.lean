module

public import MandelbrotArea.RadicalExtract
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Lower bounds from eventual nonnegativity of Taylor coefficients
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

variable {f : ℝ → ℝ}

public lemma lower_bound (p : 0 < a) (g : AnalyticOnNhd ℝ f (Ico 0 a))
    (e : ∀ n ≥ m, 0 ≤ iteratedDeriv n f 0) :
    ∃ b, ∀ s ∈ Ico 0 a, b ≤ f s := by
  have u : (0:ℝ) ∈ Ico 0 a := ⟨le_rfl,p⟩
  induction m generalizing f with
  | zero =>
    exact ⟨f 0,fun _ h ↦ jet_monotone g (fun n ↦ e _ (Nat.zero_le n)) u h h.1⟩
  | succ m ih =>
    have v : AnalyticOnNhd ℝ (deriv f) (Ico 0 a) := fun x hx ↦ (g x hx).deriv
    obtain ⟨l,h⟩ := ih v (fun n hn ↦ by rw [← iteratedDeriv_succ']; exact e _ (by omega))
    let b := min l 0
    have d : AnalyticOnNhd ℝ (fun s ↦ f s - b*s) (Ico 0 a) :=
      fun s hs ↦ (g s hs).sub (analyticAt_const.mul analyticAt_id)
    have t : MonotoneOn (fun s ↦ f s - b*s) (Ico 0 a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) d.continuousOn
        (d.differentiableOn.mono interior_subset)
      intro s hs
      have w := interior_subset hs
      have y := ((g s w).differentiableAt.hasDerivAt.sub ((hasDerivAt_id' s).const_mul b)).deriv
      change 0 ≤ deriv (f - fun y ↦ b * y) s
      rw [y,mul_one]
      exact sub_nonneg.mpr ((min_le_left l 0).trans (h _ w))
    refine ⟨f 0 + b*a,fun s hs ↦ ?_⟩
    have y := t u hs hs.1
    have z := mul_le_mul_of_nonpos_left hs.2.le (show b ≤ 0 from min_le_right _ _)
    linarith

public theorem lower_of_jets (p : 0 < a) (g : AnalyticOnNhd ℝ f (Ico 0 a))
    (e : ∀ᶠ n in atTop, 0 ≤ jet f n) :
    ∃ b, ∀ s ∈ Ico 0 a, b ≤ f s := by
  obtain ⟨m,h⟩ := eventually_atTop.1 e
  refine lower_bound (m:=m) p g fun n hn ↦ ?_
  have k := h n hn
  rwa [jet,coeff,mul_nonneg_iff_of_pos_left (by positivity),
    div_eq_mul_inv,mul_nonneg_iff_of_pos_right (by positivity)] at k

end Radical

end
end MandelbrotArea.Rigidity.Segment
