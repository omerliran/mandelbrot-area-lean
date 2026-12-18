module

public import MandelbrotArea.SatelliteChain
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
A bound along an entire radius of a satellite component

Julia's inequality at the incoming attachment controls the child
inverse multiplier on the real radius. Only an extension at the
parent is required, on a disk large enough to contain the return
path. The estimate uses the child's own speed at one.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Arc
variable {U V : ↑components} {k : ℕ} {R : ℂ → ℂ} {b : ℂ} {s r : ℝ}

@[expose] public def inward (s : ℝ) : ℂ := ((1-s:ℝ):ℂ)

public lemma inward_norm (v : s ≤ 1) : ‖inward s‖ = 1-s := by
  rw [inward,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr v)]

public lemma inward_gap (p : 0 < s) : ‖inward s-1‖ = s := by
  rw [inward,Complex.ofReal_sub,Complex.ofReal_one,sub_right_comm,sub_self,zero_sub,
    norm_neg,Complex.norm_real,Real.norm_of_nonneg p.le]

public lemma inward_mem (p : 0 < s) (v : s ≤ 1) : inward s ∈ ball (0:ℂ) 1 :=
  mem_ball_zero_iff.mpr ((inward_norm v).trans_lt (by linarith))

public lemma admissible_inward (y : 0 < r) (l : r ≤ 1) (p : 0 < s) (v : s ≤ 1)
    (t : 3*s < r*(k:ℝ)^2) : admissible k r (inward s) := by
  refine ⟨mem_ball_zero_iff.mp (inward_mem p v),?_⟩
  rw [inward_norm v,inward_gap p]
  have a : s ≤ 1-(1-s)^2 := by nlinarith
  linarith only [mul_lt_mul_of_pos_left t p,
    mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ r*(k:ℝ)^2),
    mul_le_mul_of_nonneg_right l (sq_nonneg s)]

public lemma Repels.deviation (h : Repels R b k) (p : 0 < s) (v : s ≤ 1)
    (w : dist (R (inward s)) b ≤ 1) :
    (k:ℝ)^2 * dist (R (inward s)) b ≤ 3*s := by
  have t := h.reduced (inward_mem p v)
  rw [inward_norm v,inward_gap p,← dist_eq_norm] at t
  have a : s ≤ 1-(1-s)^2 := by nlinarith
  apply le_of_mul_le_mul_left _ p
  linarith only [t,mul_le_mul_of_nonneg_right w (sq_nonneg s),
    mul_le_mul_of_nonneg_right a
      (by positivity : 0 ≤ (k:ℝ)^2 * dist (R (inward s)) b)]

public lemma RegularArc.off_center {a : ℂ} (h : RegularArc U a r)
    (v : dist b a ≤ r/4) (t : ‖b‖ = 1) : Arc U b (r/2) (extended U) := by
  have w : ball b (r/2) ⊆ ball a r :=
    ball_subset_ball' (by linarith [h.pos])
  exact ⟨t,half_pos h.pos,by linarith [h.le],h.analytic.mono w,(restrict U).mono
    inter_subset_right,fun _ l ↦ h.equation _ (w l)⟩

public theorem Contact.radial_speed (h : Contact U V b k R) {a : ℂ}
    (u : RegularArc U a r) (d : dist b a ≤ r/4)
    (p : 0 < s) (v : s ≤ 1) (g : 3*s < r/2*(k:ℝ)^2) :
    dist (Dirichlet.g V (inward s)) (rootPoint V) ≤ 12*s*NeutralCycle.speed V 1 := by
  have e := u.off_center d h.unit
  obtain ⟨w,t⟩ := h.reaches e (admissible_inward e.pos e.le p v g)
  have l := (mem_ball.mp w).le.trans e.le
  have q := h.deviation p v l
  have b0 := mem_ball.mpr (d.trans_lt (show r/4 < r by linarith [u.pos]))
  have y : R (inward s) ∈ ball a r := ball_subset_ball' (by linarith [u.pos]) w
  have n : 0 < (k:ℝ) := by exact_mod_cast zero_lt_one.trans h.many
  have b1 : NeutralCycle.speed V 1 * (k:ℝ)^2 = NeutralCycle.speed U b := h.speed
  rw [← t,rootPoint,← h.root]
  refine (u.move y b0).trans ?_
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos n)
  rw [mul_assoc (12*s),b1]
  linarith only [mul_le_mul_of_nonneg_right (u.lower b b0) p.le,
    mul_le_mul_of_nonneg_left q u.regular.le]

public theorem Step.radial_speed (u : Step U V r) (p : 0 < s) (v : s ≤ 1) :
    dist (Dirichlet.g V (inward s)) (rootPoint V) ≤ 12*s*NeutralCycle.speed V 1 := by
  obtain ⟨b,k,R,h,w⟩ := u.attaches
  have a := angle_separation h.many h.unit h.primitive
  have l : (2:ℝ) ≤ k := by exact_mod_cast h.many
  have n : 1 ≤ k*(r/4) := a.trans (mul_le_mul_of_nonneg_left w (by positivity))
  have t : 2 ≤ (k:ℝ)^2 * (r/4) := by
    rw [sq,mul_assoc]
    exact l.trans (le_mul_of_one_le_right (by positivity) n)
  exact h.radial_speed u.disk w p v (by linarith)

end NeutralCycle

end
end MandelbrotArea.Periods
