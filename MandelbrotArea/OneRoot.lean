module

public import MandelbrotArea.PhysicalGrowth
public import MandelbrotArea.CubicQuotient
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A holomorphic function with constant boundary modulus and one simple zero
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

public structure Region (U : Set ℂ) (F : ℂ → ℂ) (L : ℝ) : Prop where
  positive : 0 < L
  op : IsOpen U
  bounded : Bornology.IsBounded U
  ana : AnalyticOnNhd ℂ F (closure U)
  edge : ∀ x ∈ frontier U, ‖F x‖ = L

public structure OneRoot (U : Set ℂ) (F : ℂ → ℂ) (L : ℝ) (a : ℂ) : Prop
    extends Region U F L where
  mem : a ∈ U
  root : F a = 0
  simple : deriv F a ≠ 0
  unique : ∀ x ∈ U, F x = 0 → x = a

namespace Region
variable (s : Region U F L)
include s

public lemma interior (v : x ∈ closure U) (u : ‖F x‖ < L) : x ∈ U := by
  by_contra t
  exact u.ne (s.edge x ⟨v,fun h ↦ t (interior_subset h)⟩)

public lemma reaches (c : x ∈ U) (b : ‖F x-y‖ < L-‖y‖) : y ∈ F '' U := by
  have p := lt_of_le_of_lt (norm_nonneg _) b
  by_contra e
  have nz (z) (v : z ∈ closure U) : F z - y ≠ 0 :=
    sub_ne_zero.mpr fun t ↦ e ⟨z,s.interior v (by rw [t]; linarith),t⟩
  have h : AnalyticOnNhd ℂ (fun z ↦ (F z-y)⁻¹) (closure U) := fun z v ↦
    ((s.ana z v).sub analyticAt_const).inv (nz z v)
  have d : ‖(F x-y)⁻¹‖ ≤ (L-‖y‖)⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le s.bounded
      h.differentiableOn.diffContOnCl ?_ (subset_closure c)
    intro z v
    rw [norm_inv,inv_le_inv₀ (norm_pos_iff.mpr (nz z (frontier_subset_closure v))) p]
    rw [← s.edge _ v]
    exact norm_sub_norm_le _ _
  rw [norm_inv,inv_le_inv₀ (norm_pos_iff.mpr (nz _ (subset_closure c))) p] at d
  exact b.not_ge d

end Region

namespace OneRoot
variable (s : OneRoot U F L a)
include s

public lemma quotient_ne (v : x ∈ closure U) : dslope F a x ≠ 0 := by
  by_cases e : x = a
  · rw [e,dslope_same]
    exact s.simple
  intro t
  have y := sub_smul_dslope F a x
  rw [t,smul_zero,s.root,sub_zero] at y
  exact e (s.unique _ (s.interior v (by rw [← y,norm_zero]; exact s.positive)) y.symm)

public lemma divide (h : AnalyticOnNhd ℂ G (closure U))
    (u : ∀ x ∈ closure U, ‖G x‖ ≤ B) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closure U) ∧
      (∀ x ∈ closure U, ‖g x‖ ≤ 2*B/L) ∧
      ∀ x ∈ closure U, G x - G a = F x * g x := by
  let g := fun x ↦ dslope G a x / dslope F a x
  have t : AnalyticOnNhd ℂ g (closure U) :=
    fun z v ↦ (h _ v).dslope.div (s.ana _ v).dslope (s.quotient_ne v)
  have e (x) (v : x ∈ closure U) : G x - G a = F x * g x := by
    have y := sub_smul_dslope F a x
    rw [s.root,sub_zero,smul_eq_mul] at y
    rw [← sub_smul_dslope,smul_eq_mul,← y,mul_assoc,
      show dslope F a x * g x = dslope G a x from mul_div_cancel₀ _ (s.quotient_ne v)]
  refine ⟨g,t,?_,e⟩
  intro x v
  refine Complex.norm_le_of_forall_mem_frontier_norm_le s.bounded
    t.differentiableOn.diffContOnCl ?_ v
  intro z b
  have q := frontier_subset_closure b
  have d := norm_sub_le (G z) (G a)
  rw [e _ q,norm_mul,s.edge _ b] at d
  rw [le_div_iff₀ s.positive]
  linarith only [d,u _ q,u _ (subset_closure s.mem)]

end OneRoot

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
