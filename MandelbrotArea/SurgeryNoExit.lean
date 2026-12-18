module

public import MandelbrotArea.SurgeryCenterLevels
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
# No earlier phase of a connected return window can exit the fixed source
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


public lemma proper_edge (h : QuadraticLike f S D) (d : Continuous f)
    (v : z ∈ closure S) (m : f z ∈ D) : z ∈ S := by
  obtain ⟨r,p,j⟩ := Metric.isOpen_iff.mp h.open_target _ m
  have k := h.proper _ ((closedBall_subset_ball (half_lt_self p)).trans j)
    (isCompact_closedBall _ _)
  have t : z ∈ closure (S ∩ f ⁻¹' closedBall (f z) (r/2)) := by
    rw [inter_comm,mem_closure_iff_nhdsWithin_neBot,nhdsWithin_inter_of_mem
      (mem_nhdsWithin_of_mem_nhds (d.continuousAt (closedBall_mem_nhds _ (half_pos p))))]
    exact mem_closure_iff_nhdsWithin_neBot.mp v
  exact (closure_minimal Subset.rfl k.isClosed t).1

public structure Fixed (c : ℂ) (q : ℕ) (U S : Set ℂ) (η : ℝ) : Prop where
  positive : 0 < η
  inside : closure S ⊆ U
  original : ∀ j, point c 0 (j*q) ∈ S
  vary : ∀ x ∈ ball c η, ∃ D, closure U ⊆ D ∧ QuadraticLike ((quad x)^[q]) S D

public theorem fixed (a : Level c q U W) :
    ∃ S η, Fixed c q U S η := by
  obtain ⟨S,η,p,d,k,h⟩ := family a
  exact ⟨S,η,p,d,fun i ↦ k (mem_thickening_iff.mpr
    ⟨_,a.multiple i,by rw [point,dist_self]; exact p⟩),h⟩

namespace Fixed

variable {η : ℝ} (frame : Fixed c q U S η)
include frame

public lemma isOpen : IsOpen S := by
  obtain ⟨_,_,h⟩ := frame.vary _ (mem_ball_self frame.positive)
  exact h.open_source

public lemma pull (t : IsPreconnected E) (k : c ∈ E) (p : E ⊆ ball c η)
    (y : ∀ x ∈ E, point x 0 ((j+1)*q) ∈ U) :
    ∀ x ∈ E, point x 0 (j*q) ∈ S := by
  let F := fun x : ℂ ↦ point x 0 (j*q)
  have v : Continuous F :=
    (Expansion.point_continuous _).comp (continuous_id.prodMk continuous_const)
  have b : F '' E ⊆ S := by
    refine includes (t.image _ v.continuousOn) frame.isOpen ⟨_,⟨_,k,rfl⟩,frame.original j⟩ ?_
    rintro _ ⟨x,m,rfl⟩ d
    obtain ⟨D,u,h⟩ := frame.vary x (p m)
    refine proper_edge h (Envelope.entire _ _).continuous d (u (subset_closure ?_))
    have l := y x m
    rw [Nat.succ_mul,add_comm,point,iterate_add_apply] at l
    exact l
  exact fun x m ↦ b ⟨x,m,rfl⟩

/-- This is an assertion for the whole connected parameter set,
including any narrow channels through which the critical value travels. -/
public theorem no_exit (t : IsPreconnected E) (k : c ∈ E) (p : E ⊆ ball c η)
    (y : ∀ x ∈ E, point x 0 (m*q) ∈ U) (l : i < m) :
    ∀ x ∈ E, point x 0 (i*q) ∈ S := by
  induction m, l using Nat.le_induction with
  | base => exact frame.pull t k p y
  | succ m _ ih =>
    exact ih (fun x v ↦ frame.inside (subset_closure (frame.pull t k p y x v)))

end Fixed

end Perturb

end
end MandelbrotArea.Periods.Surgery
