module

public import MandelbrotArea.HybridUniqueGlue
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

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# A square bound for the exterior replacement
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
namespace Bridge
open Motion Outside Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
public lemma Match.close (v : Match a b H) :
    ∃ C > 0, ∀ x y, (∃ z ∈ body a, dist z x < 2*dist x y) →
      dist (replace a b H x) (replace a b H y) ≤ C * dist (H x) (H y) := by
  obtain ⟨A,p,u⟩ := v.relative
  obtain ⟨L,q,t⟩ := v.triples
  refine ⟨2*(A*L)+1,by positivity,fun x y k ↦ ?_⟩
  obtain ⟨z,m,h⟩ := k
  have j := t x z y (by rw [dist_comm x z];linarith [dist_nonneg (x:=x) (y:=y)])
  have s := t y z x (by rw [dist_comm y z,dist_comm y x];linarith [dist_triangle z x y])
  rw [dist_comm (H y) (H x)] at s
  have e := (u x z m).trans (mul_le_mul_of_nonneg_left j p.le)
  have l := (u y z m).trans (mul_le_mul_of_nonneg_left s p.le)
  exact (dist_triangle _ (H x) _).trans (by
    linarith [dist_triangle_right (H x) (replace a b H y) (H y)])

private lemma small_image (g : ℂ ≃ₜ ℂ) (v : x ≠ y)
    (d : AnalyticOnNhd ℂ g (ball x (2*dist x y))) :
    dist (g x) (g y) ^ 2 ≤ (256/π) * volume.real (g '' closedBall x (dist x y)) := by
  have k := inner_ball v d g.injective.injOn
  have e := measureReal_mono (μ:=volume) k
    (((isCompact_closedBall _ _).image g.continuous).measure_lt_top.ne)
  rw [Univalent.Cut.ball_area _ (by positivity)] at e
  calc
    _ = (256/π) * ((dist (g x) (g y)/16)^2*π) := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)

private lemma bigger {ν : Measure ℂ} [IsLocallyFiniteMeasure ν] (h : μ ≤ ν) (x : ℂ) (r : ℝ) :
    μ.real (closedBall x r) ≤ ν.real (closedBall x r) :=
  ENNReal.toReal_mono measure_closedBall_lt_top.ne (h _)

/-- Disks touching the filled set are charged to the original map.
The others are charged to the replacement. -/
public theorem Match.square (v : Match a b H) {g : ℂ ≃ₜ ℂ} (m : (g : ℂ → ℂ) = replace a b H) :
    ∃ (μ : Measure ℂ) (C : ℝ), IsLocallyFiniteMeasure μ ∧ SquareBound g μ C := by
  let ν := Measure.map g.symm volume
  have e (S : Set ℂ) (y : MeasurableSet S) : ν S = volume (g '' S) := by
    rw [show ν = Measure.map g.symm volume from rfl,Measure.map_apply g.symm.measurable y]
    congr 1
    ext z
    exact ⟨fun j ↦ ⟨g.symm z,j,g.apply_symm_apply _⟩,fun ⟨y,k,w⟩ ↦ by rw [← w]; simpa using k⟩
  let _ : IsFiniteMeasureOnCompacts ν := ⟨fun _ i ↦ by
    rw [e _ i.measurableSet]
    exact (i.image g.continuous).measure_lt_top⟩
  obtain ⟨L,p,s⟩ := v.close
  obtain ⟨A,t,u⟩ := v.triples
  obtain ⟨μ,C,j,h⟩ := bound_of_triples (H:=H) ⟨A,t,fun x y z d ↦
    u x y z (by linarith [dist_nonneg (x:=x) (y:=z)])⟩
  let _ : IsFiniteMeasureOnCompacts (μ+ν) := ⟨fun _ i ↦ by
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨i.measure_lt_top,i.measure_lt_top⟩⟩
  have q := h.1
  refine ⟨μ+ν,L^2*C+256/π,inferInstance,by positivity,fun x y ↦ ?_⟩
  by_cases k : ∃ z ∈ body a, dist z x < 2*dist x y
  · have l := s _ _ k
    rw [← m] at l
    calc
      _ ≤ (L * dist (H x) (H y))^2 := pow_le_pow_left₀ dist_nonneg l _
      _ ≤ L^2*C*μ.real (closedBall x (dist x y)) := by
        rw [mul_pow,mul_assoc];exact mul_le_mul_of_nonneg_left (h.2 x y) (sq_nonneg _)
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right (by positivity))
        (bigger (Measure.le_add_right le_rfl) _ _) measureReal_nonneg (by positivity)
  by_cases i : x = y
  · rw [i,dist_self];simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact mul_nonneg (by positivity) measureReal_nonneg
  have d : AnalyticOnNhd ℂ g (ball x (2*dist x y)) := by
    rw [m]
    exact v.analytic.mono fun z r n ↦ k ⟨z,n,mem_ball.mp r⟩
  have z := small_image g i d
  rw [measureReal_def,← e _ measurableSet_closedBall] at z
  exact z.trans (mul_le_mul (le_add_of_nonneg_left (by positivity))
    (bigger (Measure.le_add_left le_rfl) _ _) measureReal_nonneg (by positivity))

end Bridge
end Rim
end
end MandelbrotArea.Periods.Parapuzzle
