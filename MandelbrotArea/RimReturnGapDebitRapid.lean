module

public import MandelbrotArea.RimReturnGapDebitTwo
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
# An earlier pair bounds all terminal univalent charts of the same length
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

public theorem rapid (b : 1 ≤ B) (a : 1 ≤ C) (u : 1 ≤ L) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j i : ℕ} {R : ℝ} {g : ℂ → ℂ}, c ∉ attracting →
      Shielded c n B → j < n-i → ‖critical j c‖ ≤ C*‖critical n c‖ → Crowd.Many c j 2 L →
      Strip c n i R g → ‖deriv (Chronology.terminal c n i g) 0‖ ≤ T*‖critical n c‖ := by
  obtain ⟨k,k₀⟩ : ∃ k : ℕ, 16384 ≤ k := ⟨_,le_rfl⟩
  let V := Chronology.price (L^2) * (2*L*C^2*B)
  let T := 256*scaleCost*B*V^k
  have G := one_pos.trans_le u
  have Z := one_pos.trans_le a
  have E := one_pos.trans_le b
  have M := one_pos.trans_le scale_one
  have J := Chronology.price_pos (sq_pos_of_pos G)
  have V₀ : 0 < V := by unfold V; positivity
  have T₀ : 0 < T := by unfold T; positivity
  refine ⟨1+T,le_add_of_nonneg_right T₀.le,?_⟩
  intro c n j i R g s h l z y w
  obtain ⟨sp,a,q⟩ := shield s b h
  have p : 0 < R := (norm_nonneg _).trans_lt (w.maps _ origin)
  obtain ⟨F,P,Y⟩ := sp.half p (Nat.sub_le n i)
  have X := two_disks u y P Y (fun _ r H ↦ H.2 _ l r)
  have D := sp.positive
  have K : ‖deriv F 0‖ / unit c n B ≤ V := by
    rw [div_le_iff₀ D]
    apply X.trans
    unfold V
    rw [mul_assoc (Chronology.price _),Chronology.unit,mul_assoc _ B,mul_div_cancel₀ _ E.ne',
      mul_assoc (2*L),← mul_pow]
    gcongr
  apply (sp.radius s p k₀ a q w P).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (norm_nonneg _))
  change _ ≤ T*‖critical n c‖
  rw [show T*‖critical n c‖ = amplitude c n B*V^k by unfold T amplitude;ring]
  have U := amplitude_pos s b n
  gcongr

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
