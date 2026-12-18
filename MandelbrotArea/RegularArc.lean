module

public import MandelbrotArea.BoundaryDerivative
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

/-!
# Disks with controlled speed at a multiplier angle

At every angle other than one such a disk exists. At one it
exists for every component with a satellite attachment.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Arc

@[expose] public def speed (U : ↑components) (b : ℂ) := ‖deriv (extended U) b‖

public structure RegularArc (U : ↑components) (b : ℂ) (r : ℝ) : Prop
    extends Arc U b r (extended U) where
  regular : 0 < speed U b
  lower : ∀ z ∈ ball b r, speed U b ≤ 2 * speed U z
  upper : ∀ z ∈ ball b r, speed U z ≤ 2 * speed U b

variable {U V : ↑components} {b z w : ℂ} {r : ℝ} {k : ℕ} {R : ℂ → ℂ}

public theorem regular_disk (U : ↑components) (t : ‖b‖ = 1) (l : deriv (extended U) b ≠ 0) :
    ∃ r, RegularArc U b r := by
  have p : 0 < speed U b := norm_pos_iff.mpr l
  have d : ContinuousAt (speed U) b := (at_circle U t.le).deriv.continuousAt.norm
  obtain ⟨s,u,y⟩ := Metric.eventually_nhds_iff.mp (d.eventually
    (Ioo_mem_nhds (half_lt_self p) (show speed U b < 2*speed U b by linarith)))
  have a := Collar.spec U
  let r := min s (Collar.width U)
  have e := (a.smaller (s:=r) (lt_min u a.pos) (min_le_right _ _)).arc t
  have v (z) (hz : z ∈ ball b r) := y ((mem_ball.mp hz).trans_le (min_le_left _ _))
  exact ⟨r,e,p,fun _ hz ↦ by linarith [(v _ hz).1],fun _ hz ↦ (v _ hz).2.le⟩

public lemma Contact.disks (h : Contact U V b k R) :
    (∃ r, RegularArc U b r) ∧ (∃ s, RegularArc V 1 s) := by
  have l : b ≠ 1 := by
    intro z
    have t := (h.primitive.pow_eq_one_iff_dvd 1).mp (by rw [z,one_pow])
    exact h.many.not_ge (Nat.le_of_dvd one_pos t)
  exact ⟨regular_disk U h.unit (regular_angle U h.unit l),regular_disk V norm_one h.nonzero⟩

namespace RegularArc
variable (h : RegularArc U b r)
include h

public lemma smaller {s : ℝ} (p : 0 < s) (v : s ≤ r) : RegularArc U b s :=
  ⟨⟨h.unit,p,v.trans h.le,h.analytic.mono (ball_subset_ball v),
    (restrict U).mono inter_subset_right,fun _ hz ↦ h.equation _ (ball_subset_ball v hz)⟩,
    h.regular,fun _ hz ↦ h.lower _ (ball_subset_ball v hz),
    fun _ hz ↦ h.upper _ (ball_subset_ball v hz)⟩

public lemma move (v : z ∈ ball b r) (w0 : w ∈ ball b r) :
    dist (extended U z) (extended U w) ≤ 2*speed U b*dist z w := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_ball b r).norm_image_sub_le_of_norm_deriv_le
    (fun _ hz ↦ (h.analytic _ hz).differentiableAt) h.upper w0 v

public lemma offset (v : z ∈ ball b r) :
    dist (extended U z) (extended U b) ≤ 2*speed U b*dist z b :=
  h.move v (mem_ball_self h.pos)

public theorem disk {s : ℝ} (p : 0 < s) (u : ‖z‖ + s ≤ 1) (v : z ∈ ball b r) :
    ball (extended U z) (s * speed U b / 8) ⊆ U.val := by
  have t : ball z s ⊆ ball (0:ℂ) 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  let B := inverseBranch (central U)
  have k := koebe_quarter' (B.analytic.mono t) (B.injective.mono t)
  have i : B.g '' ball z s ⊆ U.val := (image_mono t).trans_eq (Dirichlet.image U)
  have f : extended U =ᶠ[𝓝 z] B.g := mem_of_superset (ball_mem_nhds z p)
    (fun _ hz ↦ restrict U (t hz))
  have y := h.lower z v
  rw [show speed U z = ‖deriv (extended U) z‖ from rfl,f.deriv_eq] at y
  rw [f.eq_of_nhds]
  exact (ball_subset_ball (by linarith [mul_le_mul_of_nonneg_left y p.le])).trans (k.trans i)

end RegularArc

end NeutralCycle

end
end MandelbrotArea.Periods
