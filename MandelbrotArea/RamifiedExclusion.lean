module

public import MandelbrotArea.PreimageDrop
public import MandelbrotArea.MarkedControl
public import MandelbrotArea.CuspMultiplier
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Longer critical contacts excluded on the short-center disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

public lemma small_window (p : 0 < R) (v : x ∈ ball a (Marked.windowRadius R)) :
    10^98 * 10^123 * dist x a < R := by
  have d := mem_ball.mp v
  unfold Marked.windowRadius Marked.innerRadius at d
  linarith only [p,d]

public lemma outside_short (hit : critical i x = 0)
    (l : ∀ j < q, critical j x ≠ 0) :
    Outside x q (1/2) := by
  obtain ⟨H,rfl,_⟩ := LocalSize.hit hit
  have p := period_pos H
  have y : q < period H := by
    by_contra! u
    exact l _ (by omega) (central_hit H).hit
  have b : q ≤ period H - 1 := by omega
  rintro G m w e h
  apply Marked.outside (central_hit H) (m.trans b)
  rw [← Dirichlet.image]
  exact ⟨w,mem_ball_zero_iff.mpr (by linarith only [e]),h⟩

public theorem no_longer (h : Rigidity.Anchor a R q f)
    (w : NoShort a q) (high : gapCost 4096 < R*‖centerDerivative a q‖)
    (v : x ∈ ball a (Marked.windowRadius R)) (l : i < q) :
    f x ≠ critical (i+1) x := by
  intro e
  have d := Marked.window_sub h.pos v
  have y := h.pull.ends x d
  rw [e,stage] at y
  have t := outside_short (q := q) y (h.free _ d)
  obtain ⟨z,u,m⟩ := Contraction.Carve.Clearance.earlier t (by norm_num) le_rfl l
  obtain ⟨r,o⟩ := Preimages.nearest_exists
    (Marked.first_hit h.pull (mem_ball_self h.pos) h.base) (by omega) w
  have j := o.point_drop h high (by norm_num) (small_window h.pos v) z u
  rw [e,dist_comm,return_offset] at j
  have p := norm_pos_iff.mpr (h.free _ d i l)
  linarith only [j,m,sq_pos_of_pos p]

end
end MandelbrotArea.Periods.Ramified
