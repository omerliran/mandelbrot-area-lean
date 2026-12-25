module

public import MandelbrotArea.LittleBoundaryAgreement
public import MandelbrotArea.BasinPhase
public import MandelbrotArea.NeutralBoundary
public import MandelbrotArea.MarkedZero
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
# The multiplier obstruction to a constant attracting disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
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

variable {h : ℂ ≃ₜ ℂ}

public lemma Chart.iterate (s : Chart ((quad c)^[n]) (filled ((quad c)^[n]) U) w h)
    (i : z ∈ filled ((quad c)^[n]) U) (m : ℕ) :
    h ((quad c)^[n*m] z) = (quad w)^[m] (h z) := by
  obtain ⟨D,_,l,j⟩ := s.near
  rw [iterate_mul]
  induction m with
  | zero => rfl
  | succ m ih =>
    have d : ((quad c)^[n])^[m] z ∈ filled ((quad c)^[n]) U := by
      intro k
      rw [← iterate_add_apply]
      exact i _
    rw [iterate_succ_apply',iterate_succ_apply' (quad w),j _ (l d),ih]

public lemma Chart.multiplier (s : Chart ((quad c)^[n]) (filled ((quad c)^[n]) U) w h)
    (i : z ∈ interior (filled ((quad c)^[n]) U)) (j : (quad c)^[n*m] z = z) :
    mulAt c z (n*m) = mulAt w (h z) m := by
  have a := s.conformal.analyticOnNhd isOpen_interior z i
  have d := h.injective.injOn.deriv_ne_zero isOpen_interior i a
  have e : h ∘ (quad c)^[n*m] =ᶠ[𝓝 z] (quad w)^[m] ∘ h :=
    (isOpen_interior.eventually_mem i).mono fun _ k ↦ s.iterate (interior_subset k) m
  have u := (state w (h z) m).2.comp z a.differentiableAt.hasDerivAt
  have b : HasDerivAt (h : ℂ → ℂ) (deriv h z) ((quad c)^[n*m] z) := by
    rw [j]
    exact a.differentiableAt.hasDerivAt
  have q := (b.comp z (state c z (n*m)).2).unique (u.congr_of_eventuallyEq e)
  rw [mul_comm _ (deriv h z)] at q
  exact mul_left_cancel₀ d q

public lemma Chart.cycle (s : Chart ((quad c)^[n]) (filled ((quad c)^[n]) U) w h)
    (i : z ∈ interior (filled ((quad c)^[n]) U)) (j : (quad c)^[n*m] z = z) :
    h z ∈ interior (body w) ∧ (quad w)^[m] (h z) = h z ∧
      mulAt w (h z) m = mulAt c z (n*m) := by
  refine ⟨?_,?_,(s.multiplier i j).symm⟩
  · rw [← s.image,← h.image_interior]
    exact mem_image_of_mem h i
  rw [← s.iterate (interior_subset i) m,j]

public lemma Chart.level (s : Chart ((quad c)^[n]) (filled ((quad c)^[n]) U) w h)
    (i : z ∈ interior (body w)) (j : (quad w)^[m] z = z) :
    c ∈ Periods.level (n*m) ‖mulAt w z m‖ := by
  rw [← s.image,← h.image_interior] at i
  obtain ⟨x,k,rfl⟩ := i
  have d : (quad c)^[n*m] x = x := h.injective ((s.iterate (interior_subset k) m).trans j)
  exact ⟨x,(state _ _ _).1.trans d,congrArg norm (s.multiplier k d)⟩

public lemma small_level (p : 0 < n) (b : 0 ≤ r) (k : r < 1) :
    volume (Periods.level n r) = 0 := by
  rcases b.eq_or_lt with t|t
  · subst r
    apply measure_mono_null _ ((collision_finite p.ne').measure_zero volume)
    rintro c ⟨z,l,j⟩
    obtain _|m := n
    · omega
    obtain ⟨i,_,v,_⟩ := hit_zero m (c:=c) (p:=z) (norm_eq_zero.mp j)
    have u : IsPeriodicPt (quad c) (m+1) z := (state _ _ _).1.symm.trans l
    have g : IsPeriodicPt (quad c) (m+1) 0 := v ▸ u.apply_iterate i
    have e := (g.apply_iterate 1).eq
    simp only [iterate_one,quad,zero_pow (by decide : 2 ≠ 0),zero_add] at e
    show critical (m+1) c = critical 0 c
    rw [critical_eq,critical_eq,iterate_zero_apply]
    exact e
  exact level_null p t k.le

public lemma interior_cycle (p : 0 < n) (s : QuadraticLike ((quad c)^[n]) U V)
    (u : (0:ℂ) ∈ filled ((quad c)^[n]) U) (j : c ∈ attracting) :
    ∃ (m : ℕ) (z : ℂ), 0 < m ∧ z ∈ interior (filled ((quad c)^[n]) U) ∧
      (quad c)^[n*m] z = z ∧ ‖mulAt c z (n*m)‖ < 1 := by
  obtain ⟨m,v⟩ := mem_iUnion.mp j
  obtain ⟨x,d⟩ := mem_test.mp v
  obtain ⟨z,b,t,_⟩ := ReturnJet.critical_phase d
  have y : Tendsto (fun i : ℕ ↦ n*i) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_left i p) tendsto_id
  unfold ReturnJet.Approaches at t
  have w : z ∈ filled ((quad c)^[n]) U := by
    apply s.compact.isClosed.mem_of_tendsto (t.comp y)
    filter_upwards with i l
    rw [comp_apply,← iterate_mul (quad c) m (n*i),Nat.mul_left_comm,iterate_mul,← iterate_add_apply]
    exact u _
  have e : IsPeriodicPt (quad c) m z := b.fix
  refine ⟨m,z,b.pos,stable_interior s.open_source s.compact (attracts_stable b) w,
    (e.const_mul n).eq,?_⟩
  obtain ⟨μ,r,a⟩ := b.derivative
  rw [Nat.mul_comm,NeutralCycle.weight_pow b.fix,norm_pow]
  rw [r.unique (state _ _ _).2] at a
  exact pow_lt_one₀ (norm_nonneg _) a p.ne'

end Rim
end
end MandelbrotArea.Periods.Parapuzzle
