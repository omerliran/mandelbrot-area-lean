module

public import MandelbrotArea.RimReturnTimingCount
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# Unrestricted polynomial exponents in the radial mass estimate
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

namespace Timing
open Surgery.VariableDisk QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {N J : ℕ} {ξ ω δ γ σ θ μ ρ : ℝ}

public lemma split (p : 0 < μ) (t : 0 < T)
    (g : ∀ i ∈ I, μ ≤ ‖dyn c (i+1)‖)
    (h : ∀ D : ℝ, 0 < D → ∀ J : Finset ℕ, J ⊆ I →
      (∀ i ∈ J, D ≤ ‖dyn c (i+1)‖ ∧ ‖dyn c (i+1)‖ ≤ 16*D) → (J.card:ℝ) ≤ T) :
    (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ T/(μ*(1-Real.exp (-1))) := by
  by_contra! v
  obtain ⟨y,_,J,r,G,H⟩ := Surgery.VariableDisk.band p t one_pos le_rfl g v
  rw [sub_self,zero_mul,Real.exp_zero,mul_one] at H
  apply H.not_ge (h _ (by positivity : 0 < μ*Real.exp y) J r ?_)
  intro i m
  refine ⟨(G i m).1,(G i m).2.le.trans ?_⟩
  rw [Real.exp_add,← mul_assoc,mul_comm (16:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (show Real.exp 1 ≤ 16 by linarith only [Real.exp_one_lt_three]) (by positivity)

public theorem mass (b : 0 < B) (v : 0 ≤ ξ) (a : 0 < A) (w : 0 ≤ ω) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c : ℂ} {n : ℕ} {d : ℝ} {I : Finset ℕ},
      c ∉ attracting → Pace c n B ξ → Slope c n A ω →
      (∀ i ∈ I, i < n ∧ d ≤ Prefix.stretch c n i ∧ Prefix.stretch c n i < d+1) →
      (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ M*Real.exp ((ξ+ω)*d) := by
  obtain ⟨K,t,F⟩ := count b v
  have z : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let M := K*A*Real.exp ω/(1-Real.exp (-1))
  refine ⟨M,by unfold M;positivity,?_⟩
  intro c n d I s h u Y
  let μ := (A*Real.exp (ω*(d+1)))⁻¹
  have o : 0 < μ := by unfold μ;positivity
  have R (i) (r : i ∈ I) : μ ≤ ‖dyn c (i+1)‖ := by
    have q := norm_pos_iff.mpr (no_short_of_out s (i+1)).nonzero
    rw [← inv_le_inv₀ q o]
    unfold μ
    rw [inv_inv]
    exact (u i (Y i r).1).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Y i r).2.2.le w)) a.le)
  refine (split o (by positivity : 0 < K*Real.exp (ξ*d)) R ?_).trans_eq ?_
  · intro D y J j U
    exact F s h y (fun i e ↦ ⟨(Y i (j e)).1,(Y i (j e)).2.1,(Y i (j e)).2.2,U i e⟩)
  unfold M μ
  rw [add_mul,mul_add,mul_one,Real.exp_add,Real.exp_add]
  field_simp

end Timing

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
