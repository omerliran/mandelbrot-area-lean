module

public import MandelbrotArea.MultiplierAccess
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Analytic continuation across a multiplier angle

For continuation on a disk of radius d around a point of the unit circle,
the estimate reaches every multiplier in the concentric disk of radius
d/(40q). The boundary point itself is included.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

/-- Continuation need only be single valued as a function of the
multiplier. A cycle solving the equations can be chosen separately
at each argument. -/
public structure Arc (U : ↑components) (b : ℂ) (d : ℝ) (F : ℂ → ℂ) : Prop where
  unit : ‖b‖ = 1
  pos : 0 < d
  le : d ≤ 1
  analytic : AnalyticOnNhd ℂ F (ball b d)
  agrees : EqOn F (Dirichlet.g U) (ball b d ∩ ball 0 1)
  equation : ∀ z ∈ ball b d, ∃ y : ℂ, cycleSystem (period U-1) (F z,y) = (0,z)

namespace Arc
variable {U : ↑components} {b z w : ℂ} {d : ℝ} {F : ℂ → ℂ}

@[expose] public def hub (b : ℂ) (d : ℝ) := (1-(d/4:ℝ):ℂ)*b

@[expose] public def move (b : ℂ) (d : ℝ) (z : ℂ) := hub b d + (d/4:ℝ)*z

@[expose] public def cost (q : ℕ) (d : ℝ) := Access.price (d/4) (5*q)

variable (h : Arc U b d F)
include h

public lemma bound (l : z ∈ ball b d) : ‖F z‖ ≤ 6 := by
  obtain ⟨y,e⟩ := h.equation _ l
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at e
  dsimp only at e
  refine Dirichlet.parameter_norm (z:=y) (Nat.succ_pos _) e.1 ?_
  rw [e.2]
  have k := mem_ball.mp l
  have v := norm_le_norm_sub_add z b
  rw [← dist_eq_norm,h.unit] at v
  linarith [h.le]

public lemma norm_hub : ‖hub b d‖ = 1-d/4 := by
  rw [hub,norm_mul,h.unit,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_of_nonneg (by linarith [h.le])]

public lemma distance : dist (hub b d) b = d/4 := by
  rw [dist_eq_norm,hub,show (1-(d/4:ℝ):ℂ)*b-b = -(↑(d/4:ℝ)*b) by ring,
    norm_neg,norm_mul,h.unit,mul_one,Complex.norm_real,Real.norm_of_nonneg (by linarith [h.pos])]

public lemma offset (z : ℂ) : dist (move b d z) (hub b d) = d/4*‖z‖ := by
  rw [dist_eq_norm,move,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by linarith [h.pos])]

public lemma lands (l : ‖z‖ ≤ 2) : move b d z ∈ ball b d := by
  have t := dist_triangle (move b d z) (hub b d) b
  rw [h.distance,h.offset] at t
  exact mem_ball.mpr (by nlinarith [h.pos])

public theorem access : Access U (hub b d) (d/4) (F ∘ move b d) := by
  refine ⟨by linarith [h.pos],by rw [h.norm_hub]; linarith,fun z l ↦ ?_,fun z l ↦ ?_,
    fun z l ↦ h.bound (h.lands l.le)⟩
  · exact (h.analytic _ (h.lands (mem_closedBall_zero_iff.mp l))).comp
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  · have t := norm_le_norm_sub_add (move b d z) (hub b d)
    rw [← dist_eq_norm,h.norm_hub,h.offset] at t
    exact h.agrees ⟨h.lands (by linarith : ‖z‖ ≤ 2),
      mem_ball_zero_iff.mpr (by nlinarith [h.pos])⟩

public theorem near {N : ℕ} (p : 0 < N) (m : 8*jac U ≤ 2^N)
    (k : dist w b ≤ d/(8*N)) :
    dist (F w) (central U).val^2 * π ≤ 16 * Access.price (d/4) N * volume.real U.val := by
  have a : 0 < d/4 := by linarith [h.pos]
  let z := (w-hub b d) / ↑(d/4:ℝ)
  have e : move b d z = w := by
    rw [move]
    unfold z
    rw [mul_div_cancel₀ _ (by exact_mod_cast a.ne' : (↑(d/4:ℝ):ℂ) ≠ 0)]
    ring
  have v := dist_triangle w b (hub b d)
  rw [dist_comm b,h.distance] at v
  have u : ‖z‖ ≤ 1+1/(2*(N:ℝ)) := by
    unfold z
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg a.le,div_le_iff₀ a,← dist_eq_norm]
    refine v.trans ((add_le_add_left k _).trans_eq ?_)
    field_simp
    ring
  have t := h.access.estimate p m u
  rwa [comp_apply,e] at t

public theorem reaches (k : dist w b ≤ d/(40*period U)) :
    dist (F w) (central U).val^2 * π ≤ 16 * cost (period U) d * volume.real U.val := by
  refine h.near (by have := period_pos U; positivity) (Dirichlet.cost U) ?_
  push_cast
  convert k using 2
  ring

public theorem contact :
    dist (F b) (central U).val^2 * π ≤ 16 * cost (period U) d * volume.real U.val :=
  h.reaches (by rw [dist_self]; have := h.pos; positivity)

end Arc

end
end MandelbrotArea.Periods
