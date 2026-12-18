module

public import MandelbrotArea.RescaleSignedWindow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A coverage test with no products of enlarged magnitudes
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

open ReturnJet.Reciprocal
namespace Signed
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {ξ ν μ : ℂ} {C : ℝ}

open Ramified.Landing.FullPull.Gap

/-- At a small critical value, control an entire range of periods
using only the signed partial sums, the sum of squares and one
derivative at the opposite end of the range. -/
public theorem samples :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ δ : ℝ, 0 < δ → ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧
      ∀ c : ℂ, InfiniteReturns c → ¬Ample c → ∀ K r : ℝ, 0 < K → 0 < r →
        ∃ᶠ n in atTop, ‖critical n c‖ < r ∧ ‖dyn c (n+1)‖ ≤ A ∧ Shielded c n B ∧
          ∀ {m : ℕ} {T : ℝ}, Budget c m T → C*T*‖critical n c‖^2 ≤ 1 →
            ‖dyn c (m+1)‖ ≤ K → proximity c (n-1) < (1+δ)*proximity c (n+1+m) := by
  obtain ⟨A,t,H⟩ := shielded_samples
  have p : 1 ≤ A := by linarith only [t]
  refine ⟨A,p,?_⟩
  intro δ h
  obtain ⟨γ,v,u⟩ := small_step h
  obtain ⟨L,k,Y⟩ := Local.quiet_scaled p v
  obtain ⟨B,b,J⟩ := H L (zero_le_one.trans k)
  obtain ⟨C,q,F⟩ := window v b
  refine ⟨B,C,b,q,?_⟩
  intro c s z K r o e
  have a := s.exceptional_mem
  apply ((J c s r e).and_eventually
    ((Y a z (one_pos.trans_le p)).and (F a.2 z K o))).mono
  rintro n ⟨⟨d,w,x,y⟩,g,W⟩
  exact ⟨d,w,y,fun {_ _} l I Z ↦ combine a.2 v u (g w x) (W y l I Z)⟩

public theorem coverage (s : InfiniteReturns c) (p : 0 < δ)
    (h : ∀ A B C : ℝ, 1 ≤ A → 1 ≤ B → 1 ≤ C → ∃ K r : ℝ, 0 < K ∧ 0 < r ∧
      ∀ᶠ n in atTop, ‖critical n c‖ < r → ‖dyn c (n+1)‖ ≤ A → Shielded c n B →
        ∃ m T, Budget c m T ∧ C*T*‖critical n c‖^2 ≤ 1 ∧ ‖dyn c (m+1)‖ ≤ K ∧
          (1+δ)*proximity c (n+1+m) ≤ proximity c (n-1)) : Ample c := by
  by_contra f
  obtain ⟨A,o,U⟩ := samples
  obtain ⟨B,C,b,v,W⟩ := U _ p
  obtain ⟨K,r,k,q,G⟩ := h A B C o b v
  obtain ⟨_,⟨d,y,x,J⟩,E⟩ := ((W c s f K r k q).and_eventually G).exists
  obtain ⟨m,T,l,t,e,w⟩ := E d y x
  exact (J l t e).not_ge w

end Signed

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
