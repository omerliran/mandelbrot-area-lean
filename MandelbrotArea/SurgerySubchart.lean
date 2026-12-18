module

public import MandelbrotArea.SurgeryMovedInjective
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
# Smaller charts cover the compact sets of a quadratic-like return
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


/-- A compact subset of a chart is contained in a smaller concentric
subchart, without any boundary extension requirement. -/
public lemma absorb (d : DiskMap φ U) (k : IsCompact S) (h : S ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ S ⊆ φ '' ball 0 r := by
  have l : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ x ∈ φ '' ball 0 r := by
    intro x m
    obtain ⟨z,v,rfl⟩ := d.bij.surjOn (h m)
    obtain ⟨r,t,u⟩ := exists_between (mem_ball_zero_iff.mp v)
    exact ⟨r,(norm_nonneg _).trans_lt t,u,_,mem_ball_zero_iff.mpr t,rfl⟩
  apply k.induction_on (p:=fun A ↦ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ A ⊆ φ '' ball 0 r)
  · exact ⟨1/2,by norm_num,by norm_num,empty_subset _⟩
  · rintro _ _ v ⟨r,p,t,m⟩
    exact ⟨r,p,t,v.trans m⟩
  · rintro _ _ ⟨r,p,t,m⟩ ⟨s,q,u,y⟩
    exact ⟨max r s,p.trans_le (le_max_left _ _),max_lt t u,
      union_subset (m.trans (image_mono (ball_subset_ball (le_max_left _ _))))
        (y.trans (image_mono (ball_subset_ball (le_max_right _ _))))⟩
  intro x v
  obtain ⟨r,p,t,m⟩ := l x v
  exact ⟨φ '' ball 0 r,mem_nhdsWithin_of_mem_nhds ((d.openImage _ isOpen_ball
    (ball_subset_ball t.le)).mem_nhds m),r,p,t,Subset.rfl⟩

public lemma trim_radius (a : Level c (n+1) U W) (t : Charts c n U W φ ψ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ filled ((quad c)^[n+1]) U ⊆ φ '' ball 0 r ∧
      closure U ⊆ ψ '' ball 0 (r^2) := by
  obtain ⟨s,v,l,k⟩ := absorb t.source a.restriction.compact (fun _ m ↦ m 0)
  obtain ⟨p,d,u,h⟩ := absorb t.target a.restriction.relatively_compact a.restriction.inside
  let m := max s p
  have b : m < 1 := max_lt l u
  have g := v.trans_le (le_max_left s p)
  have e : 0 < m := g
  refine ⟨(1+m)/2,by positivity,by linarith,
    k.trans (image_mono (ball_subset_ball ?_)),h.trans (image_mono (ball_subset_ball ?_))⟩
  · linarith [show s ≤ m from le_max_left _ _]
  nlinarith only [sq_nonneg (1-m),show p ≤ m from le_max_right _ _]

public lemma chart_scaled (p : 0 < r) (a : AnalyticOnNhd ℂ f (ball 0 r))
    (i : InjOn f (ball 0 r)) : DiskMap (narrow r f) (f '' ball 0 r) := by
  have t : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  have y : BijOn (fun z : ℂ ↦ (r:ℂ)*z) disk (ball 0 r) := by
    refine ⟨fun _ m ↦ scale_ball p m,fun _ _ _ _ e ↦ mul_left_cancel₀ t e,?_⟩
    intro z m
    refine ⟨z/r,mem_ball_zero_iff.mpr ?_,mul_div_cancel₀ _ t⟩
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_one p]
    exact mem_ball_zero_iff.mp m
  exact DiskMap.of_bij (fun z m ↦ (a _ (y.mapsTo m)).comp
    (analyticAt_const.mul analyticAt_id)) (i.bijOn_image.comp y)

public lemma closure_image (a : ContinuousOn f (closedBall 0 r)) :
    closure (f '' ball 0 r) ⊆ f '' closedBall 0 r :=
  closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image_of_continuousOn a).isClosed

end Perturb

end
end MandelbrotArea.Periods.Surgery
