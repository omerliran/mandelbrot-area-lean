module

public import MandelbrotArea.RimReturnGapChronologyCharge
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
# The cost is already present in any fixed final fraction of the orbit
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

public theorem short (p : 0 < δ) (b : 1 ≤ B) (e : 0 < ε) (k : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1+δ)*proximity c (n+1+m) ≤ proximity c n →
        ε ≤ ‖dyn c (n+1)‖ →
          ∃ I : Finset ℕ, Active c n ((1+T)*‖critical n c‖) I ∧
            (∀ i ∈ I, k*(n-i) ≤ n) ∧
            1 < T * ∑ i ∈ I, ‖critical n c‖^2*FoldScale.rate c i := by
  obtain ⟨C,u,H⟩ := Subperiod.witness (2*(k+2)) b p (by decide : 0 < 2)
  obtain ⟨T,t,V⟩ := truncated p b u (half_pos e)
  refine ⟨T,t,?_⟩
  intro c s f
  filter_upwards [H s f,V s f] with n W U
  intro m h l g r
  have Y := (mul_le_mul_of_nonneg_left
    (proximity_mono c (show n+1+m ≤ 2*(n+1)-1 by omega))
    (show 0 ≤ 1+δ by positivity)).trans
    (g.trans (proximity_mono c (Nat.sub_le n 1)))
  obtain ⟨j,L,_,d,q⟩ := W h Y
  rw [Rescaling.critical_step] at r
  rw [show 2*(k+2)*(j+1) = k*(2*(j+1))+4*(j+1) by ring] at L
  obtain ⟨I,E,J,Z⟩ := U h l g (by linarith only [r]) (by omega : 2*(j+1) ≤ n) d q
  refine ⟨I,E,?_,Z⟩
  intro i m
  have a := J i m
  exact (Nat.mul_le_mul_left k (by omega : n-i ≤ 2*(j+1))).trans (by omega)

public theorem coverage (p : 0 < δ) (b : 1 ≤ B) (e : 0 < ε) (k : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1+δ)*proximity c (n+1+m) ≤ proximity c n ∧
        ε ≤ ‖dyn c (n+1)‖ ∧
          ∀ I : Finset ℕ, Active c n ((1+T)*‖critical n c‖) I →
            (∀ i ∈ I, k*(n-i) ≤ n) →
            T * ∑ i ∈ I, ‖critical n c‖^2*FoldScale.rate c i ≤ 1) → Ample c := by
  obtain ⟨T,t,H⟩ := short p b e k
  refine ⟨T,t,?_⟩
  intro c s N
  by_contra f
  obtain ⟨n,⟨m,l,h,d,r,x⟩,V⟩ := (N.and_eventually (H s f)).exists
  obtain ⟨I,E,J,Z⟩ := V h l d r
  exact Z.not_ge (x _ E J)

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
