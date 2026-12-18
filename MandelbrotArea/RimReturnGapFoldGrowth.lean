module

public import MandelbrotArea.RimReturnGapFoldCost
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
# Every fixed phase enlargement requires sufficiently many connected encounters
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

public lemma Active.count (a : Active c n R I) (s : Folds.Sparse c n R k) :
    I.card ≤ k := by
  let F := fun i ↦ n-(i+1)
  have e : InjOn F ↑I := by
    intro i l j m h
    have p := (a i l).1
    have q := (a j m).1
    unfold F at h
    omega
  rw [← Finset.card_image_of_injOn e]
  apply s
  intro i m
  obtain ⟨j,t,rfl⟩ := Finset.mem_image.mp m
  exact (a j t).2

public theorem growth (p : 0 < δ) (b : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ {T : ℝ}, 0 < T →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1+δ)*proximity c (n+1+m) ≤ proximity c n →
          ∃ I : Finset ℕ, Active c n ((1+T)*‖critical n c‖) I ∧
            T < L ^ (2^I.card : ℕ) := by
  obtain ⟨L,u,H⟩ := cost p b
  refine ⟨L,u,?_⟩
  intro c s f T t
  filter_upwards [H s f t] with n W
  intro m h l d
  obtain ⟨I,E,Y⟩ := W h l d
  have V := Y I
  simp only [Finset.inter_self,Finset.sdiff_self,Finset.sum_empty,add_zero,
    ← mul_div_assoc,mul_one,lt_div_iff₀ t,one_mul] at V
  exact ⟨I,by rwa [add_mul,one_mul],V⟩

public theorem coverage (p : 0 < δ) (b : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ∀ k : ℕ,
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1+δ)*proximity c (n+1+m) ≤ proximity c n ∧
        Folds.Sparse c n ((1+L^(2^k:ℕ))*‖critical n c‖) k) → Ample c := by
  obtain ⟨L,u,H⟩ := growth p b
  refine ⟨L,u,?_⟩
  intro c s k N
  by_contra f
  have v := one_pos.trans_le u
  obtain ⟨n,⟨m,l,h,d,e⟩,W⟩ := (N.and_eventually (H s f
    (show 0 < L^(2^k:ℕ) by positivity))).exists
  obtain ⟨I,E,Y⟩ := W h l d
  exact Y.not_ge (pow_le_pow_right₀ u (Nat.pow_le_pow_right (by decide) (E.count e)))

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
