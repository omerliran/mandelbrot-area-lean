module

public import MandelbrotArea.SurgeryPreserve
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
# A smaller source and the varied target give a proper quadratic-like map
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Perturb

variable {W D A' : Set ℂ} {q : ℕ}


public lemma smaller_square (p : 0 < r) (z : ℂ) :
    z ∈ ball (0:ℂ) r ↔ z^2 ∈ ball (0:ℂ) (r^2) := by
  rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_pow]
  exact ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) (by decide),
    fun h ↦ lt_of_pow_lt_pow_left₀ 2 p.le h⟩

public lemma proper (p : 0 < r) (b : ContinuousOn φ (closedBall 0 r))
    (a : Continuous f) (i : InjOn g (closedBall 0 (r^2)))
    (e : ∀ z ∈ closedBall (0:ℂ) r, f (φ z) = g (z^2))
    (k : IsCompact S) (t : S ⊆ g '' ball 0 (r^2)) :
    IsCompact ((φ '' ball 0 r) ∩ f ⁻¹' S) := by
  have v : (φ '' ball 0 r) ∩ f ⁻¹' S = (φ '' closedBall 0 r) ∩ f ⁻¹' S := by
    refine Subset.antisymm (inter_subset_inter_left _ (image_mono ball_subset_closedBall)) ?_
    rintro _ ⟨⟨z,m,rfl⟩,u⟩
    obtain ⟨w,h,j⟩ := t u
    rw [e z m] at j
    have q : z^2 ∈ closedBall (0:ℂ) (r^2) :=
      mem_closedBall_zero_iff.mpr (by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp m) _)
    have l := i (ball_subset_closedBall h) q j
    exact ⟨⟨z,(smaller_square p z).mpr (l ▸ h),rfl⟩,u⟩
  rw [v]
  exact ((isCompact_closedBall _ _).image_of_continuousOn b).inter_right (k.isClosed.preimage a)

/-- A sufficient condition with the variable target chart defined
directly in squared coordinates. -/
public theorem restriction (d : DiskMap φ U) (l : φ 0 = 0)
    (p : 0 < r) (v : r < 1) (a : AnalyticOnNhd ℂ g (closedBall 0 (r^2)))
    (i : InjOn g (closedBall 0 (r^2))) (h : closure U ⊆ g '' ball 0 (r^2))
    (w : AnalyticOnNhd ℂ f univ) (e : ∀ z ∈ closedBall (0:ℂ) r, f (φ z) = g (z^2)) :
    QuadraticLike f (φ '' ball 0 r) (g '' ball 0 (r^2)) := by
  have u : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball v
  have b := d.analytic.continuousOn.mono u
  have k := (isCompact_closedBall _ _).image_of_continuousOn b
  have s := chart_scaled p (d.analytic.mono (ball_subset_closedBall.trans u))
    (d.bij.injOn.mono (ball_subset_closedBall.trans u))
  have t := chart_scaled (sq_pos_of_pos p) (a.mono ball_subset_closedBall)
    (i.mono ball_subset_closedBall)
  refine ⟨chart_open s,chart_open t,k.of_isClosed_subset isClosed_closure (closure_image b),
    ?_,w.mono (subset_univ _),?_,fun K m j ↦ proper p b
      (continuous_iff_continuousAt.mpr fun x ↦ (w x (mem_univ _)).continuousAt) i e j m,
    _,_,s,t,by simp [narrow,l],?_⟩
  · exact (closure_mono (image_subset_iff.mpr
      (fun _ m ↦ d.bij.mapsTo (u (ball_subset_closedBall m))))).trans h
  · rintro _ ⟨z,m,rfl⟩
    exact ⟨z^2,(smaller_square p z).mp m,(e z (ball_subset_closedBall m)).symm⟩
  intro z m
  simp only [narrow,e _ (ball_subset_closedBall (scale_ball p m)),mul_pow,Complex.ofReal_pow]

end Perturb

end
end MandelbrotArea.Periods.Surgery
