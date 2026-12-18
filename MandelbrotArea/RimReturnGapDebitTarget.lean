module

public import MandelbrotArea.RimReturnGapDebitSpacing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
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
# A large target still reaches zero after an arbitrary number of cuts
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
namespace ProjectionRate
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma scale_mark (t : 0 < ‖v‖) (z : 0 < r) (a : 256*scaleCost*r ≤ A)
    (u : 1 ≤ K) (m : 1 ≤ 4*scaleCost*K*‖v‖) (o : 16384 ≤ k)
    (x : A*K^k < D) : 4*r < ‖v‖/16 * D := by
  have l := one_pos.trans_le scale_one
  have j := one_pos.trans_le u
  have y := (show 0 < 256*scaleCost*r by positivity).trans_le a
  have v₀ := le_self_pow₀ u (by omega : k ≠ 0)
  have p := (mul_le_mul_of_nonneg_left v₀ y.le).trans_lt x
  linarith only [mul_le_mul_of_nonneg_right m z.le,mul_lt_mul_of_pos_right p t,
    mul_le_mul_of_nonneg_right a (mul_pos j t).le]

public theorem Spacing.next (sp : Spacing c n ρ) (s : c ∉ attracting)
    (p : 0 < R) (o : 16384 ≤ k) (a : 256*scaleCost*‖critical n c‖ ≤ A)
    (t : Strip c n (i+1) R g) (P : Projection c (punctures c R ρ (n-(i+1))) F)
    (x : A*(‖deriv F 0‖/ρ)^k < ‖deriv (Chronology.terminal c n (i+1) g) 0‖) :
    ∃ f G, Strip c n i R f ∧ Projection c (punctures c R ρ (n-i)) G ∧
      A*(‖deriv G 0‖/ρ)^k < ‖deriv (Chronology.terminal c n i f) 0‖ := by
  have l := t.before
  have J : n-i = n-(i+1)+1 := by omega
  by_cases h : c ∈ g '' Renorm.disk
  · obtain ⟨v,e,d⟩ := h
    have y := mem_ball_zero_iff.mp e
    have v₀ := t.off_center s d
    have z := norm_pos_iff.mpr (LocalSize.no_zero s n)
    have r := sp.positive
    have Z := scale_mark v₀ z a (sp.projected p (Nat.sub_le _ _) P) (sp.reaches s t p P e d) o x
    rw [← t.final_value] at Z
    obtain ⟨w,u,q,M⟩ := mark_scaled t.final_ana t.simple (by positivity)
      (by linarith only [y]) Z
    obtain ⟨φ,B⟩ := bypass v₀ y
    have U : g w ∉ punctures c R ρ (n-(i+1)+1) :=
      fun p ↦ p.2 _ (Nat.lt_succ_self _) M
    obtain ⟨G,N,E⟩ := debit_power P (next_subset _ _ _ _) t.ana
      (t.maps_into p r) e d u q.le U B o
    obtain ⟨f,V₀,H⟩ := t.cut e d B
    refine ⟨f,G,V₀,by rwa [J],?_⟩
    have Y := one_pos.trans_le scale_one
    have W : 0 ≤ A := (show 0 ≤ 256*scaleCost*‖critical n c‖ by positivity).trans a
    have V := mul_lt_mul_of_pos_right x
      (show 0 < ‖deriv φ 0‖ by linarith only [v₀,B.low])
    rw [slope_product s t V₀ H]
    apply lt_of_le_of_lt _ V
    rw [div_pow,div_pow,mul_assoc A,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right E (by positivity)) W
  obtain ⟨f,u,y⟩ := t.skip h
  refine ⟨f,F,u,by rw [J]; exact restrict P (next_subset _ _ _ _),?_⟩
  rw [slope_product s t u (K:=1) (by rwa [mul_one]),mul_one]
  exact x

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
