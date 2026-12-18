module

public import MandelbrotArea.RimReturnGapDebitTarget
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
# A polynomial bound on an inverse chart from a single earlier projection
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

public theorem Spacing.radius (sp : Spacing c n ρ) (s : c ∉ attracting)
    (p : 0 < R) (o : 16384 ≤ k) (a : 256*scaleCost*‖critical n c‖ ≤ A)
    (b : ρ*‖dyn c n‖ ≤ A)
    (t : Strip c n i R g) (P : Projection c (punctures c R ρ (n-i)) F) :
    ‖deriv (Chronology.terminal c n i g) 0‖ ≤ A*(‖deriv F 0‖/ρ)^k := by
  have r := sp.positive
  induction i generalizing g F with
  | zero =>
    have Z := sp.projected p (Nat.sub_le _ _) P
    have X := lift_slope P t.ana t.base (t.maps_into p r)
    have U : 0 ≤ A := (mul_nonneg r.le (norm_nonneg _)).trans b
    rw [Chronology.terminal,Nat.sub_zero,
      deriv_comp _ (iterate_entire c _ _ (mem_univ _)).differentiableAt
        (t.ana _ origin).differentiableAt,t.base,show critical 0 c = c from rfl,
      (state c c n).2.deriv,norm_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_self_pow₀ Z (by omega : k ≠ 0)) U)
    change ‖dyn c n‖ * ‖deriv g 0‖ ≤ _
    rw [← mul_div_assoc,le_div_iff₀ r]
    linarith only [mul_le_mul_of_nonneg_right b (norm_nonneg (deriv F 0)),
      mul_le_mul_of_nonneg_left X (mul_nonneg r.le (norm_nonneg (dyn c n)))]
  | succ i ih =>
    by_contra! x
    obtain ⟨f,G,u,H,y⟩ := sp.next s p o a t P x
    exact y.not_ge (ih u H)

public theorem Spacing.interval (sp : Spacing c n ρ) (s : c ∉ attracting)
    (d : 0 < r) (l : m ≤ n)
    (w : ∀ i, n-m ≤ i → i < n → ‖critical n c‖+r ≤ ‖critical i c‖)
    (P : Projection c (punctures c (‖critical n c‖+r) ρ m) F)
    (o : 16384 ≤ k) (a : 256*scaleCost*‖critical n c‖ ≤ A)
    (b : ρ*‖dyn c n‖ ≤ A) :
    r ≤ Gap.price * (A*(‖deriv F 0‖/ρ)^k) := by
  obtain ⟨g,U,H⟩ := passes s d (Nat.sub_le _ _) w
  rw [← Nat.sub_sub_self l] at P
  rw [mul_comm] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (sp.radius s (by positivity) o a b U P) Gap.price_pos.le)

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
