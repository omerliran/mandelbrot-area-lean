module

public import MandelbrotArea.ShapeLinear
public import MandelbrotArea.DeepTrap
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Dynamical distortion with a large clearance radius
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public lemma slow_deriv (h : DeepLanding c n r B)
    (v : dist x c < r) (s : 3*dist x c ≤ ε*r) :
    ‖mulAt c x n - dyn c n‖ ≤ ε*‖dyn c n‖ := by
  have k : MapsTo (deriv ((quad c)^[n])) (ball c r) (closedBall (dyn c n) (3*‖dyn c n‖)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,(state _ _ _).2.deriv]
    apply (norm_sub_le _ _).trans
    have j := (h.move le_rfl (ball_subset_closedBall hz)).2
    change ‖mulAt c z n‖+‖dyn c n‖ ≤ _
    linarith only [j]
  have m : AnalyticOnNhd ℂ ((quad c)^[n]) (ball c r) :=
    (iterate_entire c n).mono (subset_univ _)
  rw [show dyn c n = deriv ((quad c)^[n]) c from (state c c n).2.deriv.symm] at k
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball m.deriv.differentiableOn
    k (mem_ball.mpr v)
  rw [dist_eq_norm,(state _ _ _).2.deriv,(state _ _ _).2.deriv] at d
  apply d.trans
  rw [div_mul_eq_mul_div,div_le_iff₀ h.radius]
  unfold dyn
  linarith only [mul_le_mul_of_nonneg_right s (norm_nonneg (orbit c c n).2)]

public lemma slow_image (h : DeepLanding c n r B)
    (v : dist x c < r) (s : 3*dist x c ≤ ε*r) :
    ‖(quad c)^[n] x - critical n c - dyn c n*(x-c)‖ ≤ ε*‖dyn c n‖*‖x-c‖ := by
  let G := fun z ↦ (quad c)^[n] z - dyn c n*z
  have m (z : ℂ) : HasDerivAt G (mulAt c z n-dyn c n) z := by
    simpa [mulAt] using ((state c z n).2.fun_sub ((hasDerivAt_id' z).const_mul (dyn c n)))
  have k (z) (hz : z ∈ closedBall c (dist x c)) : ‖deriv G z‖ ≤ ε*‖dyn c n‖ := by
    rw [(m z).deriv]
    exact slow_deriv h ((mem_closedBall.mp hz).trans_lt v)
      (by linarith only [mem_closedBall.mp hz,s])
  have y := (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (m z).differentiableAt) k (mem_closedBall_self dist_nonneg)
    (mem_closedBall.mpr le_rfl)
  rw [show G x - G c = (quad c)^[n] x - critical n c - dyn c n*(x-c) by
    unfold G; rw [critical_eq]; ring] at y
  exact y

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
