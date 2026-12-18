module

public import MandelbrotArea.RimReturnGapCut
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Lifting a noncentral disk while tracking its derivative
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

public lemma root (h : Sheet g) (f : c ∉ g '' disk) (e : g 0 = quad c x) :
    ∃ φ, Sheet φ ∧ φ 0 = x ∧ ∀ z ∈ disk, quad c (φ z) = g z := by
  have a : AnalyticOnNhd ℂ (fun z ↦ g z-c) disk :=
    fun z m ↦ (h.ana z m).sub analyticAt_const
  have w (z) (m : z ∈ disk) : g z-c ≠ 0 :=
    fun l ↦ f ⟨z,m,sub_eq_zero.mp l⟩
  obtain ⟨φ,t,_,d⟩ := a.exists_root w (n:=2) (by decide)
  have p (z) (m : z ∈ disk) : quad c (φ z) = g z := by
    rw [quad,← d _ m,sub_add_cancel]
  have q (z) (m : z ∈ disk) : quad c (-φ z) = g z := by
    rw [quad,neg_sq]; exact p z m
  have K : φ 0 ^ 2 = x^2 := add_right_cancel ((p 0 origin).trans e)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp K with j|j
  · exact ⟨φ,⟨t,fun _ l _ r u ↦ h.inj l r (by rw [← p _ l,← p _ r,u])⟩,j,p⟩
  exact ⟨fun z ↦ -φ z,⟨fun z m ↦ (t z m).neg,fun _ l _ r u ↦ h.inj l r
    (by rw [← q _ l,← q _ r];exact congrArg (quad c) u)⟩,neg_eq_iff_eq_neg.mpr j,q⟩

public lemma slope (c : ℂ) (h : Sheet g) (w : Sheet φ)
    (m : ∀ z ∈ disk, quad c (φ z) = g z) (i : ℕ) :
    ‖mulAt c (φ 0) (i+1)‖ * ‖deriv φ 0‖ = ‖mulAt c (g 0) i‖ * ‖deriv g 0‖ := by
  have a := (state c (φ 0) (i+1)).2.comp 0
    (w.ana _ origin).differentiableAt.hasDerivAt
  have b := (state c (g 0) i).2.comp 0 (h.ana _ origin).differentiableAt.hasDerivAt
  have f : ((quad c)^[i+1] ∘ φ) =ᶠ[𝓝 0] ((quad c)^[i] ∘ g) := by
    filter_upwards [isOpen_ball.mem_nhds origin] with z l
    rw [comp_apply,comp_apply,iterate_succ_apply,m _ l]
  rw [← norm_mul,← norm_mul]
  exact congrArg norm (a.unique (b.congr_of_eventuallyEq f))

public lemma Route.next (h : Route c y d i g) (t : Clear c y 0 i g)
    (f : c ∉ g '' disk) (e : g 0 = quad c x) (j : d ≤ dist x y) :
    ∃ φ, Route c y d (i+1) φ ∧ Clear c y 1 (i+1) φ ∧ φ 0 = x ∧
      ‖mulAt c x (i+1)‖ * ‖deriv φ 0‖ = ‖mulAt c (g 0) i‖ * ‖deriv g 0‖ := by
  obtain ⟨φ,w,k,m⟩ := root h.sheet f e
  refine ⟨φ,⟨w,?_,?_,?_,?_⟩,?_,k,?_⟩
  · rw [iterate_succ_apply,m _ origin,h.endAt]
  · intro z u
    rw [iterate_succ_apply,m _ u]
    exact h.target _ u
  · rintro (_|n) l
    · rw [iterate_zero_apply,k]; exact j
    rw [iterate_succ_apply,m _ origin]
    exact h.away _ (by omega)
  · intro x l y u v
    rw [comp_apply,comp_apply,iterate_succ_apply,iterate_succ_apply,m _ l,m _ u] at v
    exact h.injects l u v
  · rintro (_|n) l b z u
    · omega
    rw [iterate_succ_apply,m _ u]
    exact t n (Nat.zero_le _) (by omega) _ u
  rw [← k,slope c h.sheet w m i]

public lemma start (c y : ℂ) (p : 0 < d) :
    ∃ g, Route c y d 0 g ∧ Clear c y 1 0 g ∧ g 0 = y ∧ ‖deriv g 0‖ = d := by
  let g := fun z : ℂ ↦ (d:ℂ)*z+y
  have b := Complex.ofReal_ne_zero.mpr p.ne'
  have a : Sheet g :=
    ⟨fun _ _ ↦ (analyticAt_const.mul analyticAt_id).add analyticAt_const,
      fun _ _ _ _ e ↦ mul_left_cancel₀ b (add_right_cancel e)⟩
  have e : g 0 = y := by simp [g]
  refine ⟨g,⟨a,e,?_,fun _ j ↦ by omega,a.inj⟩,fun _ _ j ↦ by omega,e,?_⟩
  · intro z m
    rw [iterate_zero_apply,mem_ball,dist_eq_norm]
    unfold g
    rw [add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp m)
  rw [show deriv g 0 = _ from (((hasDerivAt_id' (0:ℂ)).const_mul (d:ℂ)).add_const y).deriv,
    mul_one,Complex.norm_real,Real.norm_of_nonneg p.le]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
