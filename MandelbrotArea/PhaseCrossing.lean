module

public import MandelbrotArea.PrecriticalMotion
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
At a meeting of a moving preimage with the moving
critical orbit, compare their velocities. The derivative of the
difference transforms by the dynamical derivative alone.
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Schottky
noncomputable section

variable {a : ℂ} {r : ℝ} {i j k : ℕ} {f g : ℂ → ℂ}

lemma quad_velocity (p : AnalyticAt ℂ f a) :
    deriv (fun t ↦ quad t (f t)) a = 2*f a * deriv f a + 1 := by
  simpa [quad] using ((p.differentiableAt.hasDerivAt.pow 2).fun_add (hasDerivAt_id' a)).deriv

public theorem Pull.crossing_at (h : Pull a r i f) (y : 0 < r)
    (v : f a = critical k a) (b : ∀ j < k+i, critical j a ≠ 0) :
    dyn a k * deriv (critical (k+i)) a =
      dyn a (k+i) * (deriv (critical k) a - deriv f a) := by
  induction i generalizing f k with
  | zero =>
    have d : f =ᶠ[𝓝 a] fun _ ↦ 0 := by
      filter_upwards [ball_mem_nhds a y] with t ht using h.ends t ht
    simp only [Nat.add_zero,d.deriv_eq,deriv_const,sub_zero]
  | succ i ih =>
    have e := ih (k := k+1) h.forward (by rw [v]; rfl)
      (by rwa [show k+1+i = k+(i+1) by omega])
    rw [show k+1+i = k+(i+1) by omega, dyn_succ a k, param_succ,
      quad_velocity (h.ana a (mem_ball_self y)),v] at e
    have z := b k (by omega)
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℂ)) z)
    linear_combination e

public theorem Pull.crossing (h : Pull a r i f) (y : 0 < r)
    (v : f a = critical k a) (b : clear a r (k+i)) :
    dyn a k * deriv (critical (k+i)) a =
      dyn a (k+i) * (deriv (critical k) a - deriv f a) :=
  h.crossing_at y v (b a (mem_ball_self y))

public lemma critical_split (a : ℂ) (k i : ℕ) :
    (quad a)^[i] (critical k a) = critical (k+i) a := by
  rw [critical_eq,critical_eq,add_comm k,iterate_add_apply]

public lemma misses (p : Pull a r i f) (h : clear a r (k+j)) (v : i < j) :
    ∀ t ∈ ball a r, critical k t ≠ f t := by
  intro t ht e
  apply h t ht (k+i) (by omega)
  rw [← critical_split,e]
  exact p.ends _ ht

public lemma Pull.exists_crossing (h : clear a r (k+i)) (y : 0 < r)
    (z : critical (k+i) a = 0) :
    ∃ f, Pull a r i f ∧ f a = critical k a ∧
      dyn a k * deriv (critical (k+i)) a =
        dyn a (k+i) * (deriv (critical k) a - deriv f a) := by
  obtain ⟨f,p,w⟩ := moving h (show i ≤ k+i by omega)
    ((critical_split a k i).trans z) y
  exact ⟨f,p,w,p.crossing y w h⟩

end
end MandelbrotArea.Schottky
