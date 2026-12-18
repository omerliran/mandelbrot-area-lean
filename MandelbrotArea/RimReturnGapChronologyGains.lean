module

public import MandelbrotArea.RimReturnGapChronologyLocal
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
# Relative growth over the final fraction and improvements to any fixed multiple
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

public theorem relative (p : 0 < δ) (b : 1 ≤ B) (m : ℕ) (v : 0 < k) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Shielded c n B →
        (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ I : Finset ℕ, Active c n ((1+T)*‖critical n c‖) I ∧
          (∀ i ∈ I, m*(n-i) ≤ n) ∧
          ‖dyn c n‖ < T * ∑ i ∈ I, ‖critical n c‖*FoldScale.rate c i := by
  obtain ⟨C,u,H⟩ := Subperiod.witness (2*(m+2)) b p v
  obtain ⟨T,t,U⟩ := local_sum b u
  refine ⟨T,t,?_⟩
  intro c s f
  filter_upwards [H s f] with n W
  intro h r
  obtain ⟨j,l,_,w,q⟩ := W h r
  rw [show 2*(m+2)*(j+1) = m*(2*(j+1))+4*(j+1) by ring] at l
  obtain ⟨I,d,e,x⟩ := U s h (by omega) w q
  refine ⟨I,d,?_,x⟩
  intro i h
  have a := e i h
  exact (Nat.mul_le_mul_left m (by omega : n-i ≤ 2*(j+1))).trans (by omega)

public theorem relative_coverage (p : 0 < δ) (b : 1 ≤ B) (m : ℕ) (v : 0 < k)
    (s : c ∉ attracting)
    (h : ∀ T : ℝ, 1 ≤ T → ∃ᶠ n in atTop, Shielded c n B ∧
      (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
      ∀ I : Finset ℕ, Active c n ((1+T)*‖critical n c‖) I →
        (∀ i ∈ I, m*(n-i) ≤ n) →
        T * ∑ i ∈ I, ‖critical n c‖*FoldScale.rate c i ≤ ‖dyn c n‖) : Ample c := by
  obtain ⟨T,t,H⟩ := relative p b m v
  by_contra f
  obtain ⟨n,⟨u,x,g⟩,W⟩ := ((h _ t).and_eventually (H s f)).exists
  obtain ⟨I,d,e,r⟩ := W u x
  exact r.not_ge (g I d e)

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
