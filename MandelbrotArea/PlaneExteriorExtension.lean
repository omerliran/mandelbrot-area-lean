module

public import MandelbrotArea.PlaneExteriorUniform
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

/-!
# A joint motion on the full plane from density of the exterior
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Outside
open Motion Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}

/-- A disk of connected parameters with a base whose exterior is dense. -/
public structure Disk (a : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  sub : ball a R ⊆ M
  dense : Dense (body a)ᶜ

public theorem disk (p : 0 < R) (s : ball a R ⊆ M) (r : Repelling a) : Disk a R := by
  refine ⟨p,s,?_⟩
  rw [dense_iff_closure_eq,closure_compl,
    Recurrence.Fatou.empty_interior (s (mem_ball_self p)) r,compl_empty]

public lemma Disk.center (h : Disk a R) : a ∈ M := h.sub (mem_ball_self h.pos)

public lemma Disk.small (h : Disk a R) (t : c ∈ ball a R) (l : z ∉ body a) :
    value a z < (superF 2).p c := by
  rw [critical_height (h.sub t)]
  exact lt_of_le_of_ne (value_le _ _) (mt (body_iff h.center).mpr l)

public lemma Disk.outside (h : Disk a R) (t : c ∈ ball a R) (l : z ∉ body a) :
    rayMotion a c z ∉ body c := by
  rw [body_iff (h.sub t),rayMotion_value (h.small t l)]
  exact mt (body_iff h.center).mpr l

public lemma Disk.back (h : Disk a R) (t : c ∈ ball a R) (l : z ∉ body a) :
    rayMotion c a (rayMotion a c z) = z := by
  change external a (Julia.coord c (rayMotion a c z)) = z
  rw [rayMotion_coord (h.small t l),invert h.center l]

@[expose] public def part (a : ℂ) (r : ℝ) := ball (0 : ℂ) r ∩ (body a)ᶜ

public lemma Disk.bounded (h : Disk a R) (p : 0 < r) :
    ∃ B : ℝ, BoundedHolomorphicMotion a R (part a r) B (rayMotion a) := by
  obtain ⟨C,v,d⟩ := ray_uniform
  refine ⟨C+r,⟨h.pos,?_,?_,?_⟩,by positivity,?_⟩
  · intro x j
    exact invert h.center j.2
  · intro x j c t
    have q : 0 < ‖Julia.coord a x‖ := by rw [coord_norm]; exact value_pos _ _
    have m : ‖Julia.coord a x‖ < (superF 2).p c := by
      rw [coord_norm]; exact h.small t j.2
    exact external_analyticAt_param q m
  · intro c t x i y j w
    rw [← h.back t i.2,← h.back t j.2,w]
  · intro c t x i
    have u := d a h.center c (h.sub t) x i.2
    have b := mem_ball.mp i.1
    rw [dist_zero_right] at b
    exact (norm_le_norm_sub_add _ x).trans (add_le_add u b.le)

public lemma Disk.extend (h : Disk a R) :
    ball (0 : ℂ) r ⊆ closure (part a r) :=
  fun x m ↦ isOpen_ball.inter_closure ⟨m,h.dense x⟩

@[expose] public def move (a c z : ℂ) :=
  motionExt (part a (‖z‖+1)) (rayMotion a) c z

public lemma Disk.limit (h : Disk a R) (t : c ∈ ball a R) (s : z ∈ ball (0:ℂ) r) :
    Tendsto (rayMotion a c) (𝓝[(body a)ᶜ] z)
      (𝓝 (motionExt (part a r) (rayMotion a) c z)) := by
  obtain ⟨B,m⟩ := h.bounded (pos_of_mem_ball s)
  have d := motionExt_tendsto m t (h.extend s)
  rwa [part,nhdsWithin_inter_of_mem
    (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds s))] at d

public lemma inside (z : ℂ) : z ∈ ball (0:ℂ) (‖z‖+1) := by simp

public lemma Disk.agree (h : Disk a R) (t : c ∈ ball a R) (s : z ∈ ball (0:ℂ) r) :
    move a c z = motionExt (part a r) (rayMotion a) c z := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (h.dense z)
  exact tendsto_nhds_unique (h.limit t (inside z)) (h.limit t s)

public lemma Disk.ray (h : Disk a R) (t : c ∈ ball a R) (s : z ∉ body a) :
    move a c z = rayMotion a c z := by
  obtain ⟨B,m⟩ := h.bounded (show 0 < ‖z‖+1 by positivity)
  exact motionExt_eq_on m t (show z ∈ part a (‖z‖+1) from ⟨inside z,s⟩)

public lemma Disk.start (h : Disk a R) (z : ℂ) : move a a z = z := by
  obtain ⟨B,m⟩ := h.bounded (show 0 < ‖z‖+1 by positivity)
  exact motionExt_base m (h.extend (inside z))

public lemma Disk.analytic (h : Disk a R) (z : ℂ) :
    AnalyticOnNhd ℂ (fun c ↦ move a c z) (ball a R) := by
  obtain ⟨B,m⟩ := h.bounded (show 0 < ‖z‖+1 by positivity)
  exact motionExt_analytic m (h.extend (inside z))

public lemma Disk.injective (h : Disk a R) (t : c ∈ ball a R) : Injective (move a c) := by
  intro x y e
  let r := ‖x‖+‖y‖+1
  have j : x ∈ ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right]; unfold r; linarith [norm_nonneg y]
  have k : y ∈ ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right]; unfold r; linarith [norm_nonneg x]
  obtain ⟨B,m⟩ := h.bounded (pos_of_mem_ball j)
  rw [h.agree t j,h.agree t k] at e
  exact motionExt_injOn m t (h.extend j) (h.extend k) e

public lemma Disk.joint (h : Disk a R) (t : c ∈ ball a R) (z : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ ↦ move a p.1 p.2) (c,z) := by
  obtain ⟨B,m⟩ := h.bounded (show 0 < ‖z‖+1 by positivity)
  have u := (isOpen_ball.prod isOpen_ball).eventually_mem
    (show (c,z) ∈ ball a R ×ˢ ball (0:ℂ) (‖z‖+1) from ⟨t,inside z⟩)
  exact ((motionExt_continuousOn_prod m).continuousAt
    (mem_of_superset u (prod_mono Subset.rfl h.extend))).congr_of_eventuallyEq
      (u.mono fun _ v ↦ h.agree v.1 v.2)

public lemma Disk.continuous (h : Disk a R) (t : c ∈ ball a R) :
    Continuous (move a c) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (h.joint t z).comp (f := fun w : ℂ ↦ (c,w))
      (continuous_const.prodMk continuous_id).continuousAt

end Outside
end
end MandelbrotArea.Periods.Parapuzzle
