module

public import MandelbrotArea.RimReturnGapChronologyInitial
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
# The initial part of the pullback must carry positive total cost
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
namespace Chronology
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma choose (A ε K M : ℝ) (e : 0 < ε) (k : 1 ≤ K) :
    ∃ τ T : ℝ, 64*τ < ε ∧ K*τ ≤ 1 ∧ 1 ≤ T ∧
      ∀ x y : ℝ, x ≤ M → T*y ≤ 1 →
        (x/T+32*y)*Real.exp (expense A*A) ≤ τ := by
  let τ := min (ε/128) (1/K)
  have z := one_pos.trans_le k
  have q : 0 < τ := lt_min (by positivity) (by positivity)
  let T := max 1 ((M+32)*Real.exp (expense A*A)/τ)
  have t : 1 ≤ T := le_max_left _ _
  have b := one_pos.trans_le t
  have v : 64*τ < ε := by
    linarith only [show τ ≤ ε/128 from min_le_left _ _,e]
  have u : K*τ ≤ 1 := (le_div_iff₀' z).mp (min_le_right _ _)
  refine ⟨τ,T,v,u,t,?_⟩
  intro x y a h
  have Y : (M+32)*Real.exp (expense A*A) ≤ T*τ := (div_le_iff₀ q).mp (le_max_right _ _)
  apply le_of_mul_le_mul_left _ b
  refine le_trans ?_ Y
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [mul_add,mul_div_cancel₀ _ b.ne']
  linarith only [h,a]

public theorem truncated (p : 0 < δ) (b : 1 ≤ B) (k : 1 ≤ C) (e : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, ∀ {m j : ℕ}, Shielded c n B → m ≤ n →
        (1+δ)*proximity c (n+1+m) ≤ proximity c n →
        ε ≤ ‖critical n c‖*‖dyn c n‖ →
        2*(j+1) ≤ n → ‖critical j c‖ ≤ C*‖critical n c‖ →
        1 ≤ C*(‖critical n c‖*‖dyn c j‖) →
          ∃ I : Finset ℕ, Active c n ((1+T)*‖critical n c‖) I ∧
            (∀ i ∈ I, n-2*(j+1) ≤ i) ∧
            1 < T * ∑ i ∈ I, ‖critical n c‖^2*FoldScale.rate c i := by
  obtain ⟨K,d,H⟩ := FoldScale.forced p b
  obtain ⟨A,a,U⟩ := initial_bound b k
  obtain ⟨M,_,Y⟩ := FoldScale.uniform b
  obtain ⟨τ,T,x,y,t,V⟩ := choose A ε K M e d
  have t₀ := one_pos.trans_le t
  refine ⟨T,t,?_⟩
  intro c s f
  filter_upwards [H s f t₀] with n W
  intro m j h l g r u w q
  have P := norm_pos_iff.mpr (LocalSize.no_zero s n)
  obtain ⟨G,D,I,E,J,L⟩ := short_prefix s (sq_pos_of_pos P) (mul_pos t₀ P) u
  refine ⟨I,by rwa [add_mul,one_mul],J,?_⟩
  by_contra! R
  have z := V _ _ (Y s h).2 R
  rw [FoldScale.initial s t₀] at L
  have o : 0 < ‖critical n c‖+T*‖critical n c‖ := by positivity
  obtain ⟨F,B₀,M₀⟩ := U s h le_rfl u w q o
  rw [← Nat.sub_sub_self u] at B₀
  obtain ⟨f,D₀,Z⟩ := late s b a o (x.trans_le r) h D B₀ M₀
    ((mul_le_mul_of_nonneg_right L (Real.exp_pos _).le).trans z)
  exact (W h l g D₀.toDomain).not_ge ((mul_le_mul_of_nonneg_left Z (zero_le_one.trans d)).trans y)

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
