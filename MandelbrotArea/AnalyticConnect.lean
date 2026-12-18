module

public import MandelbrotArea.ThinDisk
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Holomorphic disks joining prescribed points in a connected open complex domain
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

namespace Sublevel
variable {U V : Set ℂ} {a b u : ℂ} {D K ε η : ℝ} {F G : ℂ → ℂ}

public theorem connector (o : IsOpen U) (p : IsPreconnected U) (h : a ∈ U) (t : b ∈ U) :
    ∃ (r : ℝ) (z : ℂ) (F : ℂ → ℂ), 0 < r ∧ z ∈ ball (0:ℂ) r ∧
      AnalyticOnNhd ℂ F (ball 0 r) ∧ MapsTo F (ball 0 r) U ∧ F 0 = a ∧ F z = b := by
  obtain ⟨g,y,l,f,e⟩ := entire_path o p h t
  have c : Continuous g := continuous_iff_continuousAt.mpr fun z ↦ (y z).continuousAt
  have m : Complex.ofReal '' Icc (0:ℝ) 1 ⊆ g ⁻¹' U := by
    rintro _ ⟨x,d,rfl⟩; exact e x d
  obtain ⟨ε,u,s⟩ := (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open
    (o.preimage c) m
  let R := 1+(1+π)/ε
  have q : 0 < R := by unfold R; positivity
  have j : (1+π)*R⁻¹ < ε := by
    rw [← div_eq_mul_inv,div_lt_iff₀ q]
    unfold R
    rw [mul_add,mul_div_cancel₀ _ u.ne']
    linarith
  let r := 1-Real.exp (-(R+1))
  let z : ℂ := 1-(Real.exp (-R):ℂ)
  have v : z ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,show z = ((1-Real.exp (-R) : ℝ):ℂ) by simp [z],
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (by linarith)))]
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith)) _
  have d : r ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  refine ⟨r,z,g ∘ strip R,dist_nonneg.trans_lt (mem_ball.mp v),v,
    fun _ w ↦ (y _).comp (strip_analytic R _ (ball_subset_ball d w)),?_,
    by simp [strip,l],by rw [comp_apply,strip_end q,f]⟩
  intro w hw
  obtain ⟨x,b,k⟩ := strip_range q hw
  exact s (mem_thickening_iff.mpr ⟨x,⟨x,b,rfl⟩,k.trans_lt j⟩)

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
