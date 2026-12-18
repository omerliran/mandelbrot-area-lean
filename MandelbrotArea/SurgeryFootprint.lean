module

public import MandelbrotArea.SurgeryOrbit
import Ray.Koebe.Koebe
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
# The normalized area of physical encounters along one backward orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

/-- A physical disk at one eighth of the quarter-theorem radius. -/
@[expose] public def Step.phase (d : Step) := Univalent.Cut.radius d.source d.mark

@[expose] public def Step.image (d : Step) := Univalent.Cut.radius d.target d.mark

public lemma Entry.image_phase {d : Step} (t : Entry c R τ L n S j d) :
    d.image = ‖dyn c j‖ * d.phase := by
  rw [Step.image,Step.phase,Univalent.Cut.radius,Univalent.Cut.radius,
    ← t.visit.chart.critical_slope t.visit.inside t.visit.here]
  ring

public lemma pull_small (h : Univalent.Sheet f) (v₀ : ‖v‖ < 1) (m : x ∈ Renorm.disk)
    (s₀ : s ≤ 1) (u : dist (f x) (f v) < 8*s*Univalent.Cut.radius f v) :
    dist x v < s*(1-‖v‖) := by
  have e : ball v (s*(1-‖v‖)) ⊆ Renorm.disk := by
    apply ball_subset_ball'
    rw [dist_zero_right]
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr v₀.le) s₀]
  have b := koebe_quarter' (h.ana.mono e) (h.inj.mono e)
  rw [show 8*s*Univalent.Cut.radius f v = s*(1-‖v‖)*‖deriv f v‖/4
    by unfold Univalent.Cut.radius; ring] at u
  obtain ⟨y,a,w⟩ := b (mem_ball.mpr u)
  exact mem_ball.mp (h.inj (e a) m w ▸ a)

namespace Run

variable (p : Run c R τ L)

@[expose] public def here (j : ℕ) (x : ℂ) :=
  dist (p.orbit j x) c < 8*(p.cuts.data j).phase ∨
    dist (p.target (x/4)) (critical j c) < 8*(p.cuts.data j).image

@[expose] public def window (j : ℕ) (s : ℝ) :=
  Projection.window (p.project j) (p.cuts.data j).mark s

public theorem contained (t : j ∈ p.cuts.indices) (m : x ∈ ball (0:ℂ) 4)
    (u : p.here j x) : x ∈ p.window j 1 := by
  have b := (p.history.entries j t).visit
  have e := mem_ball_zero_iff.mp b.inside
  refine ⟨m,mem_ball.mpr ?_⟩
  rcases u with a|a
  · refine pull_small b.chart.source e (p.in_disk t m) le_rfl ?_
    have l : (p.cuts.data j).source (p.project j x) = p.orbit j x :=
      p.orbit_project t m
    rw [l,b.here,mul_one]
    exact a
  refine pull_small b.chart.target e (p.in_disk t m) le_rfl ?_
  rw [p.target_project t m,← b.chart.critical_value b.inside b.here,mul_one]
  exact a

public lemma offset (t : j ∈ p.cuts.indices) (m : x ∈ ball (0:ℂ) 4) :
    (p.cuts.data j).phase ≤ dist (p.orbit j x) c ∧
      (p.cuts.data j).image ≤ dist (p.target (x/4)) (critical j c) := by
  have b := (p.history.entries j t).visit
  have e := mem_ball_zero_iff.mp b.inside
  have w : (8:ℝ)⁻¹ ≤ 1 := by norm_num
  have y := p.avoids t m
  change (1-‖(p.cuts.data j).mark‖)/8 ≤ _ at y
  rw [div_eq_inv_mul] at y
  constructor
  · have a := le_of_not_gt (fun k ↦ y.not_gt
      (pull_small b.chart.source e (p.in_disk t m) w k))
    have l : (p.cuts.data j).source (p.project j x) = p.orbit j x :=
      p.orbit_project t m
    norm_num [l,b.here] at a
    exact a
  have a := le_of_not_gt (fun k ↦ y.not_gt
    (pull_small b.chart.target e (p.in_disk t m) w k))
  norm_num [p.target_project t m,← b.chart.critical_value b.inside b.here] at a
  exact a

public lemma previous (t : j ∈ p.cuts.indices) (x : ℂ) :
    dist (p.orbit j x) c = ‖p.orbit (j+1) x‖^2 := by
  have l := p.history.earlier j t
  rw [orbit,show p.i-j=p.i-(j+1)+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
    add_sub_cancel_right,norm_pow]
  rfl

public lemma window_area (t : j ∈ p.cuts.indices) (e : 0 ≤ s) :
    volume.real (p.window j s) ≤
      (32*π*(1+s)*(2+s)^2)*(p.cuts.data j).margin^2 :=
  (p.projection t).area (mem_ball_zero_iff.mp (p.history.entries j t).visit.inside) e

/-- One source window bounds both the source and the target encounter.
The factor accounts for the full change of coordinates, including every
earlier retained cut. -/
public theorem area (t : j ∈ p.cuts.indices) :
    volume.real {x : ℂ | x ∈ ball (0:ℂ) 4 ∧ p.here j x} ≤
      (576*π)*(p.cuts.data j).margin^2 := by
  have u : {x : ℂ | x ∈ ball (0:ℂ) 4 ∧ p.here j x} ⊆ p.window j 1 :=
    fun _ e ↦ p.contained t e.1 e.2
  have y : p.window j 1 ⊆ ball (0:ℂ) 4 := inter_subset_left
  exact (measureReal_mono u (measure_ne_top_of_subset y measure_ball_lt_top.ne)).trans
    ((p.window_area t zero_le_one).trans_eq (by ring))

end Run

end
end MandelbrotArea.Periods.Surgery
