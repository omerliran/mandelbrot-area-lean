module

public import MandelbrotArea.RimReturnGapFoldGrowth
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
# A charge remains even after deleting any fixed number of terms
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

public lemma tail_bound (u : 1 ≤ L) (t : i ≤ k) (a : 0 ≤ A)
    (h : 1 < L^(2^i:ℕ) * (1/(2*L^(2^k:ℕ)) + A/2)) :
    1 < L^(2^k:ℕ)*A := by
  have l := one_pos.trans_le u
  have v := lt_of_lt_of_le h (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ u (Nat.pow_le_pow_right (by decide) t)) (by positivity))
  rw [mul_add,show L^(2^k:ℕ)*(1/(2*L^(2^k:ℕ))) = 1/2 by field_simp] at v
  linarith only [v]

public theorem burden (p : 0 < δ) (b : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1+δ)*proximity c (n+1+m) ≤ proximity c n →
          ∃ I : Finset ℕ, Active c n ((1+2*L^(2^k:ℕ))*‖critical n c‖) I ∧
            ∀ J : Finset ℕ, J.card ≤ k →
              1 < L^(2^k:ℕ) * ∑ i ∈ I \ J, ‖critical n c‖^2*rate c i := by
  obtain ⟨L,u,H⟩ := cost p b
  refine ⟨L,u,?_⟩
  intro c s f k
  have v := one_pos.trans_le u
  filter_upwards [H s f (show 0 < 2*L^(2^k:ℕ) by positivity)] with n W
  intro m h l d
  obtain ⟨I,E,Y⟩ := W h l d
  refine ⟨I,by rwa [add_mul,one_mul],?_⟩
  intro J t
  apply tail_bound u ((Finset.card_le_card (Finset.inter_subset_right (s₁:=I))).trans t)
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (rate_nonneg c i)
  rw [Finset.sum_div]
  exact Y J

public theorem tail_coverage (p : 0 < δ) (b : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ∀ k : ℕ,
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1+δ)*proximity c (n+1+m) ≤ proximity c n ∧
        ∃ J : Finset ℕ, J.card ≤ k ∧
          ∀ I : Finset ℕ, Active c n ((1+2*L^(2^k:ℕ))*‖critical n c‖) I →
            L^(2^k:ℕ) * ∑ i ∈ I \ J, ‖critical n c‖^2*rate c i ≤ 1) → Ample c := by
  obtain ⟨L,u,H⟩ := burden p b
  refine ⟨L,u,?_⟩
  intro c s k N
  by_contra f
  obtain ⟨n,⟨m,l,h,d,J,r,e⟩,W⟩ := (N.and_eventually (H s f k)).exists
  obtain ⟨I,E,Y⟩ := W h l d
  exact (Y J r).not_ge (e I E)

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
