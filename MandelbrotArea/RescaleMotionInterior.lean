module

public import MandelbrotArea.RescaleMotionFloor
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

/-!
# A deep return at a boundary parameter cannot model a compact interior region
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Motion
variable {S D : Set ℂ}

open Powers

public theorem interior (d : 0 < δ) (l : δ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Contacts.Deep c n B →
      closedBall (model n c) (32*δ) ⊆ MandelbrotArea.M → c ∈ _root_.interior MandelbrotArea.M := by
  obtain ⟨T,q,f⟩ := capture d l
  have t : 0 < T := by linarith only [q]
  refine ⟨1024000*T,by linarith only [q],?_⟩
  intro c n s h u
  have b := floor s (weaker h (by linarith only [q]))
  rw [model,norm_mul] at b
  have v : 0 < ‖dyn c n‖ :=
    pos_of_mul_pos_left ((by norm_num : (0:ℝ) < 1/1024).trans b) (norm_nonneg _)
  have k : ‖model n c‖ ≤ 2 :=
    critical_bound (u (mem_closedBall_self (by positivity))) 0
  rw [model,norm_mul] at k
  have w : ‖dyn c (n+1)‖ < 2*T := by
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
    linarith only [q,k]
  have y : ∀ᶠ a in 𝓝 c, ∀ i < n, 1000*T < ‖critical i a‖ * ‖dyn a n‖ := by
    apply (eventually_all_finite (finite_Iio n)).mpr
    intro i j
    apply continuousAt_const.eventually_lt ((critical_entire i).continuous.continuousAt.norm.mul
      (dyn_analytic c n).continuousAt.norm)
    change 1000*T < ‖critical i c‖ * ‖dyn c n‖
    linarith only [mul_le_mul_of_nonneg_right (h i j) v.le,mul_lt_mul_of_pos_left b t]
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [y,continuousAt_const.eventually_lt (dyn_analytic c n).continuousAt.norm v,
    (dyn_analytic c (n+1)).continuousAt.norm.eventually_lt continuousAt_const w,
    (model_analytic n c).continuousAt.preimage_mem_nhds
      (ball_mem_nhds (model n c) (by positivity : 0 < 16*δ))] with a o m r g
  apply f m r.le (fun i j ↦ (o i j).le)
  intro x e
  apply u
  rw [mem_closedBall] at e ⊢
  have z : dist (model n a) (model n c) < 16*δ := g
  linarith only [dist_triangle x (model n a) (model n c),e,z]

public theorem avoids (h : y ∈ _root_.interior MandelbrotArea.M) :
    ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧ ∀ {c : ℂ} {n : ℕ}, c ∈ frontier MandelbrotArea.M →
      Contacts.Deep c n B → r ≤ dist (model n c) y := by
  obtain ⟨R,t,u⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  let δ := min (1/2) (R/64)
  have d : 0 < δ := by unfold δ; positivity
  obtain ⟨B,b,p⟩ := interior d ((min_le_left _ _).trans_lt (by norm_num))
  refine ⟨B,R/2,b,by positivity,?_⟩
  intro c n k a
  by_contra! e
  apply k.2 (p (frontier_subset k).2 a ?_)
  intro z q
  apply u
  rw [mem_ball]
  have l : δ ≤ R/64 := min_le_right _ _
  linarith only [l,e,mem_closedBall.mp q,dist_triangle z (model n c) y]

end Motion

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
