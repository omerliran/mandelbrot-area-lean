module

public import MandelbrotArea.SatelliteContact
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
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Following the child into a continuation disk of the parent

The admissible multipliers form a horodisk tangent at one. The chord
from one to any of these multipliers stays admissible. Apply analytic
uniqueness along the chord, including the boundary endpoint.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Arc

variable {U V : ↑components} {k : ℕ} {b w z : ℂ} {r : ℝ} {R F : ℂ → ℂ}

@[expose] public def admissible (k : ℕ) (r : ℝ) (w : ℂ) :=
  ‖w‖ < 1 ∧ (2+r)*‖w-1‖^2 < r*((1-‖w‖^2)*(k:ℝ)^2)

public lemma chord (p : 0 < r) (t : admissible k r w) (l : z ∈ segment ℝ (1:ℂ) w) :
    z = 1 ∨ admissible k r z := by
  obtain ⟨a,x,ha,hx,h,rfl⟩ := l
  rcases hx.eq_or_lt with y|y
  · left
    rw [← y,add_zero] at h
    simp [h,← y]
  right
  let z := a • (1:ℂ) + x • w
  have e : ‖z‖ ≤ a+x*‖w‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul,norm_smul,norm_one,Real.norm_of_nonneg ha,Real.norm_of_nonneg hx,mul_one]
  have u := t.1
  have v : ‖z‖ < 1 := by nlinarith
  have b : x^2*(1-‖w‖^2) ≤ (1-‖z‖^2) := by
    have q := pow_le_pow_left₀ (norm_nonneg z) e 2
    have j : a=1-x := by linarith
    rw [j] at q
    linarith [mul_nonneg (mul_nonneg (show 0 ≤ 1-x by linarith) hx)
      (sub_nonneg.mpr u.le)]
  have j : ‖z-1‖ = x*‖w-1‖ := by
    have k : z-1 = x • (w-1) := by
      unfold z
      rw [show a=1-x by linarith,sub_smul,one_smul,smul_sub]
      abel
    rw [k,norm_smul,Real.norm_of_nonneg hx]
  refine ⟨v,?_⟩
  change (2+r)*‖z-1‖^2 < r*((1-‖z‖^2)*(k:ℝ)^2)
  rw [j,mul_pow]
  linarith only [mul_lt_mul_of_pos_left t.2 (sq_pos_of_pos y),
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ r*(k:ℝ)^2)]

namespace Contact
variable (h : Contact U V b k R)
include h

public theorem reaches (e : Arc U b r F) (t : admissible k r w) :
    R w ∈ ball b r ∧ F (R w) = Dirichlet.g V w := by
  let S := segment ℝ (1:ℂ) w
  have j (u) (l : u ∈ S) :
      AnalyticAt ℂ R u ∧ R u ∈ ball b r ∧ ‖u‖ ≤ 1 := by
    rcases chord e.pos t l with rfl|d
    · exact ⟨h.regular,by rw [h.attachment]; exact mem_ball_self e.pos,norm_one.le⟩
    have v := mem_ball_zero_iff.mpr d.1
    exact ⟨h.analytic _ v,h.horodisk e.pos v d.2,d.1.le⟩
  have ga : AnalyticOnNhd ℂ (extended U ∘ R) S :=
    fun u hu ↦ (e.glued.analytic _ (j u hu).2.1).comp (j u hu).1
  have za : AnalyticOnNhd ℂ (extended V) S := fun u hu ↦ at_circle _ (j u hu).2.2
  have v := ga.eqOn_of_preconnected_of_eventuallyEq za (convex_segment _ _).isPreconnected
    (left_mem_segment ℝ _ _) h.near
  have g := (j _ (right_mem_segment ℝ _ _)).2.1
  exact ⟨g,(e.local_eq g).symm.trans ((v (right_mem_segment ℝ _ _)).trans
    (restrict V (mem_ball_zero_iff.mpr t.1)))⟩

public theorem center (e : Arc U b r F) (t : 2+r < r*(k:ℝ)^2) :
    R 0 ∈ ball b r ∧ F (R 0) = (central V).val := by
  have y := h.reaches e (w:=0) ⟨by simp,by simpa using t⟩
  exact ⟨y.1,y.2.trans (inverseBranch _).center⟩

public theorem parent_area (e : Arc U b r F)
    (t : 80*period U ≤ r*((k:ℝ)^2-1)) :
    dist (central V).val (central U).val^2*π ≤
      16 * Arc.cost (period U) r * volume.real U.val := by
  have p : (1:ℝ) ≤ period U := by exact_mod_cast period_pos U
  have l : (1:ℝ) < k := by exact_mod_cast h.many
  have s : dist (R 0) b ≤ r/(40*period U) := by
    rw [dist_eq_norm]
    exact h.toRepels.center.trans ((div_le_div_iff₀ (by nlinarith) (by positivity)).mpr
      (by linarith))
  have y := h.center e (by linarith)
  rw [← y.2]
  exact e.reaches s

end Contact

end NeutralCycle

end
end MandelbrotArea.Periods
