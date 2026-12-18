module

public import MandelbrotArea.SurgeryCoordinates
public import MandelbrotArea.DiskZero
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
# A strictly trapped chart disk forces attraction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}


public lemma interior_fixed (p : 0 < r) (l : r < R)
    (h : AnalyticOnNhd ℂ f (ball 0 R))
    (b : MapsTo f (ball 0 R) (closedBall 0 r)) :
    ∃ z ∈ ball (0:ℂ) R, f z = z := by
  obtain ⟨s,j,t⟩ := exists_between l
  have a : ∀ z ∈ closedBall 0 s, DifferentiableAt ℂ (fun z ↦ z-f z) z :=
    fun _ m ↦ differentiableAt_id.sub
      (h _ (closedBall_subset_ball t m)).differentiableAt
  have u (z) (m : z ∈ sphere (0:ℂ) s) : 0 < (id z / (z-f z)).re := by
    apply Return.quotient
    rw [id_eq,sub_right_comm,sub_self,zero_sub,norm_neg,mem_sphere_zero_iff_norm.mp m]
    exact (mem_closedBall_zero_iff.mp (b
      (closedBall_subset_ball t (sphere_subset_closedBall m)))).trans_lt j
  obtain ⟨z,m,k⟩ := Return.local_zero_of_positive (p.trans j) a
    (fun _ _ ↦ differentiableAt_id) (mem_closedBall_self (p.trans j).le) rfl u
  exact ⟨z,closedBall_subset_ball t m,(sub_eq_zero.mp k).symm⟩

public theorem chart_trap (a : DiskMap φ T) (p : 0 < r) (l : r < R) (k : R < 1)
    (h : MapsTo ((quad c)^[q]) (φ '' ball 0 R) (φ '' closedBall 0 r)) :
    c ∈ test q := by
  let Q := (quad c)^[q]
  let F := fun z ↦ invFunOn φ Renorm.disk (Q (φ z))
  have s : closedBall (0:ℂ) R ⊆ Renorm.disk := closedBall_subset_ball k
  have d := (closedBall_subset_ball l).trans (ball_subset_closedBall.trans s)
  have j (z) (m : z ∈ ball (0:ℂ) R) :
      F z ∈ closedBall (0:ℂ) r ∧ φ (F z) = Q (φ z) := by
    obtain ⟨w,v,y⟩ := h (show φ z ∈ φ '' ball 0 R from ⟨_,m,rfl⟩)
    change _ = Q (φ z) at y
    have t : F z = w := by
      unfold F
      rw [← y]
      exact a.bij.invOn_invFunOn.1 (d v)
    exact ⟨t.symm ▸ v,t.symm ▸ y⟩
  have i : AnalyticOnNhd ℂ F (ball 0 R) := by
    intro z m
    have u : Q (φ z) ∈ T := (j z m).2 ▸ a.bij.mapsTo (d (j z m).1)
    have e : AnalyticAt ℂ (Q ∘ φ) z := (iterate_entire c q _ (mem_univ _)).comp
      (a.analytic z (s (ball_subset_closedBall m)))
    exact (a.inverse _ u).comp_of_eq e rfl
  obtain ⟨z,m,t⟩ := interior_fixed p l i (fun _ m ↦ (j _ m).1)
  have y := (j z m).2.symm
  rw [t] at y
  have g := (isCompact_closedBall _ _).image_of_continuousOn (a.analytic.continuousOn.mono s)
  obtain ⟨b,v⟩ := isBounded_iff_forall_norm_le.mp g.isBounded
  have w : StrictImage (φ '' ball 0 R) (φ '' closedBall 0 r) Q (|b|+1) := by
    refine ⟨by positivity,fun x e ↦ mem_ball_zero_iff.mpr ?_,
      a.openImage _ isOpen_ball (ball_subset_closedBall.trans s),
      (isCompact_closedBall _ _).image_of_continuousOn (a.analytic.continuousOn.mono d),
      image_mono (closedBall_subset_ball l),?_,h⟩
    · linarith only [v _ (image_mono ball_subset_closedBall e),le_abs_self b]
    exact (Envelope.entire _ _).differentiableOn
  have e := w.attracts ⟨z,m,rfl⟩ y
  unfold Q at e
  rw [(state c _ _).2.deriv] at e
  exact ⟨_,(state c _ _).1.trans y,e⟩

end Induced

end
end MandelbrotArea.Periods.Surgery
