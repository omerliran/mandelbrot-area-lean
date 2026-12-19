module

public import MandelbrotArea.RimReturnTimingMass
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
# Bounding high moments by earlier return times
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

public lemma annular (s : c ∉ attracting) (h : Contacts.Deep c n 1)
    (a : 0 ≤ A) (p : A < (m:ℝ)) (b : 0 < B)
    (u : ∀ t : ℝ, 0 ≤ t → ∀ I : Finset ℕ,
      (∀ i ∈ I, i < n ∧ t ≤ Prefix.stretch c n i ∧ Prefix.stretch c n i < t+1) →
      (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ B*Real.exp (A*t)) :
    High.energy c n m ≤ B/(1-Real.exp (-((m:ℝ)-A))) := by
  let X := Prefix.stretch c n
  let w := fun i ↦ Real.exp (-(A*X i))*‖dyn c (i+1)‖⁻¹
  have D (i) (j : i < n) : 0 ≤ X i := by
    rw [← Real.one_le_exp_iff]
    unfold X
    rw [radial s,one_le_div (norm_pos_iff.mpr (LocalSize.no_zero s n))]
    simpa only [one_mul] using h i j
  have E : High.energy c n m =
      ∑ i ∈ Finset.range n, Real.exp (-((m:ℝ)-A)*X i)*w i := by
    apply Finset.sum_congr rfl
    intro i _
    unfold w X High.atom
    rw [← mul_assoc,← Real.exp_add,show -((m:ℝ)-A)*Prefix.stretch c n i +
      -(A*Prefix.stretch c n i) = -((m:ℝ)*Prefix.stretch c n i) by ring,
      Real.exp_neg,Real.exp_nat_mul,radial s,← inv_pow,inv_div,div_eq_mul_inv _ ‖dyn c (i+1)‖]
  rw [E]
  by_contra! e
  obtain ⟨t,l,I,y,V,H⟩ := Surgery.VariableDisk.slice (sub_pos.mpr p) b X w
    (fun i r ↦ ⟨D i (Finset.mem_range.mp r),by unfold w;positivity⟩) e
  apply H.not_ge
  refine le_trans ?_ (show Real.exp (-(A*t))*(B*Real.exp (A*t)) = B by
    rw [Real.exp_neg];field_simp).le
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (u t l I (fun i r ↦ ⟨Finset.mem_range.mp (y r),V i r⟩)) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i r ↦ mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (V i r).1 a))) (by positivity))

public theorem energy (b : 0 < B) (v : 0 ≤ ξ) (a : 0 < A) (w : 0 ≤ ω)
    (y : ξ+ω < (m:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ} {n : ℕ},
      c ∉ attracting → Contacts.Deep c n 1 → Pace c n B ξ → Slope c n A ω →
      High.energy c n m ≤ K := by
  obtain ⟨M,p,H⟩ := mass b v a w
  have z : 0 < 1-Real.exp (-((m:ℝ)-(ξ+ω))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sub_pos.mpr y)))
  exact ⟨_,div_pos p z,fun s d h u ↦ annular s d (add_nonneg v w) y p
    (fun _ _ _ ↦ H s h u)⟩

public theorem fast (b : 0 < B) (v : 0 ≤ ξ) (y : 4*ξ < (m:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      Contacts.Deep c n 1 → Pace c n B ξ → High.energy c n m ≤ K := by
  obtain ⟨K,t,H⟩ := energy b v
    (by positivity : 0 < 4096*(B*Real.exp (4*ξ))^3)
    (by positivity : 0 ≤ 3*ξ) (m:=m) (by linarith only [y])
  exact ⟨K,t,fun s h u ↦ H s h u (u.cubic s b v)⟩

end Timing

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
