module

public import MandelbrotArea.RimReturnGapExtendWalk
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# A path to a complete circle avoiding one prescribed point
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public lemma ray (x y : ℂ) : ∃ f : ℝ → ℂ, Continuous f ∧
    ∀ t : ℝ, 0 ≤ t → dist (f t) x = t ∧ t ≤ dist y (f t) := by
  let d := dist x y
  have b : 0 ≤ d := dist_nonneg
  have v : ∃ u : ℂ, ‖u‖ = 1 ∧ y+(d:ℂ)*u=x := by
    by_cases k : x = y
    · exact ⟨1,norm_one,by simp [d,k]⟩
    have g : 0 < d := dist_pos.mpr k
    exact ⟨(x-y)/(d:ℂ),by rw [norm_div,Complex.norm_real,Real.norm_of_nonneg b,
        ← dist_eq_norm,div_self g.ne'],
      by rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr g.ne'),add_sub_cancel]⟩
  obtain ⟨u,W,E⟩ := v
  refine ⟨fun t ↦ x+(t:ℂ)*u,by fun_prop,?_⟩
  intro t p
  have A : x+(t:ℂ)*u = y+((d+t:ℝ):ℂ)*u := by
    rw [Complex.ofReal_add,add_mul,← add_assoc,E]
  constructor
  · rw [dist_eq_norm,add_sub_cancel_left,norm_mul,W,mul_one,Complex.norm_real,Real.norm_of_nonneg p]
  change t ≤ dist y (x+(t:ℂ)*u)
  rw [A,dist_comm,dist_eq_norm,add_sub_cancel_left,norm_mul,W,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (add_nonneg b p)]
  exact le_add_of_nonneg_left b

public theorem bridge (x y : ℂ) (p : 0 < r) (h : 4*r ≤ R) :
    ∃ A : ℝ, R/2 ≤ A ∧ ∃ z ∈ sphere x r, ∃ S : Set ℂ, IsPreconnected S ∧ z ∈ S ∧
      sphere x A ⊆ S ∧ (∀ u ∈ S, dist u x ≤ R) ∧ ∀ u ∈ S, r ≤ dist y u := by
  have H : ∃ A : ℝ, R/2 ≤ A ∧ A ≤ R ∧
      (∀ u ∈ sphere x A, r ≤ dist y u) := by
    rcases le_total (dist y x) (R-r) with l|l
    · refine ⟨R,by linarith only [h,p],le_rfl,?_⟩
      intro u t
      linarith only [l,mem_sphere.mp t,dist_triangle_left u x y]
    refine ⟨R/2,le_rfl,by linarith only [h,p],?_⟩
    intro u t
    linarith only [l,h,mem_sphere.mp t,dist_triangle y u x]
  obtain ⟨A,v,w,g⟩ := H
  obtain ⟨f,a,b⟩ := ray x y
  have t : r ≤ A := by linarith only [h,v,p]
  have B : f A ∈ sphere x A := mem_sphere.mpr (b _ (p.le.trans t)).1
  have T : IsPreconnected (f '' Icc r A) := isPreconnected_Icc.image f a.continuousOn
  refine ⟨A,v,f r,mem_sphere.mpr (b _ p.le).1,f '' Icc r A ∪ sphere x A,
    IsPreconnected.union (f A) ⟨A,right_mem_Icc.mpr t,rfl⟩ B T
      (isPreconnected_sphere (by simp) _ _),
    Or.inl ⟨r,left_mem_Icc.mpr t,rfl⟩,subset_union_right,?_,?_⟩
  · rintro u (⟨s,k,rfl⟩|l)
    · exact (b _ (p.le.trans k.1)).1.trans_le (k.2.trans w)
    exact (mem_sphere.mp l).trans_le w
  rintro u (⟨s,k,rfl⟩|l)
  · exact k.1.trans (b _ (p.le.trans k.1)).2
  exact g _ l

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
