module

public import MandelbrotArea.RimReturnGapFoldStep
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
# The increase in reciprocal radius at a quadratic fold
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
namespace FoldScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def rate (c : ℂ) (i : ℕ) := ‖dyn c i‖/(2*‖critical i c‖)

public lemma rate_nonneg (c : ℂ) (i : ℕ) : 0 ≤ rate c i := by unfold rate; positivity

public lemma weight_nonneg (c : ℂ) (i : ℕ) (g : ℂ → ℂ) : 0 ≤ weight c i g := by
  unfold weight; positivity

public lemma change (p : 0 < ε) (a : 0 ≤ A) (l : A*(1-ε^2)^2 ≤ 4*B*ε^2)
    (r : D*(2*ε) = A*(1+ε^2)) : D^2 ≤ A*(A+B) := by
  apply le_of_mul_le_mul_right _ (show 0 < (2*ε)^2 by positivity)
  rw [← mul_pow,r]
  linarith only [mul_le_mul_of_nonneg_left l a]

namespace Domain
variable (dom : Domain c n (i+1) R g)
include dom

public lemma fold_cost (s : c ∉ attracting)
    (h : w ∈ Renorm.disk) (z : g (w^2) = c) :
    weight c (i+1) g * (1-‖w‖^2)^2 ≤ 4*rate c i*‖w‖^2 := by
  have D := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have G := dom.positive
  have B := disk_sq (mem_ball_zero_iff.mp h)
  have K := Univalent.growth dom.ana dom.inj B
  rw [z,dom.equation,quad,norm_sub_rev,add_sub_cancel_right,norm_pow,norm_pow,
    le_div_iff₀ (sq_pos_of_pos (by rw [norm_pow] at B;linarith only [B]))] at K
  unfold weight rate
  rw [Rescaling.critical_step]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left K (norm_nonneg (dyn c i))]

public lemma fold (s : c ∉ attracting) (h : c ∈ g '' Renorm.disk) :
    ‖critical (n-(i+1)) c‖ < R ∧
      ∃ f, Domain c n i R f ∧
        weight c i f ^ 2 ≤ weight c (i+1) g * (weight c (i+1) g + rate c i) := by
  obtain ⟨f,w,F,u,e,r⟩ := dom.branched s h
  have v : 0 < ‖w‖ := by
    apply norm_pos_iff.mpr
    intro t
    rw [t,zero_pow (by decide : 2 ≠ 0),dom.equation,quad,add_eq_right] at e
    exact pow_ne_zero 2 (LocalSize.no_zero s i) e
  refine ⟨?_,_,F,change v (weight_nonneg _ _ _) (dom.fold_cost s u e) r⟩
  have U := dom.maps _ (disk_square u)
  rwa [e,← critical_eq] at U

end Domain

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
