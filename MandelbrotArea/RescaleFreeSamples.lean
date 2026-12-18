module

public import MandelbrotArea.RescaleFreeDrop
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
# An orbit test including the step immediately before the chosen return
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

open Ramified.Landing.FullPull.Gap

public theorem product_samples :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ δ : ℝ, 0 < δ → ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧
      ∀ c : ℂ, InfiniteReturns c → ¬Ample c → ∀ K r : ℝ, 0 < K → 0 < r →
        ∃ᶠ n in atTop, ‖critical n c‖ < r ∧ ‖dyn c (n+1)‖ ≤ A ∧ Shielded c n B ∧
          ∀ m ≤ n, (∀ j ≤ m, ‖critical n c‖ * upperProduct c (C*K*‖critical n c‖) j ≤ K) →
            proximity c (n-1) < (1+δ)*proximity c (n+1+m) := by
  obtain ⟨A,t,H⟩ := shielded_samples
  have p : 1 ≤ A := by linarith only [t]
  refine ⟨A,p,?_⟩
  intro δ h
  obtain ⟨γ,v,u⟩ := small_step h
  obtain ⟨L,k,Y⟩ := Local.quiet_scaled p v
  obtain ⟨B,b,J⟩ := H L (zero_le_one.trans k)
  obtain ⟨C,q,F⟩ := free_window v b
  refine ⟨B,C,b,q,?_⟩
  intro c s z K r o e
  have a := s.exceptional_mem
  apply ((J c s r e).and_eventually
    ((Y a z (one_pos.trans_le p)).and (F a z K o))).mono
  rintro n ⟨⟨d,w,x,y⟩,g,W⟩
  exact ⟨d,w,y,fun _ l Z ↦ combine a.2 v u (g w x) (W y l Z)⟩

/-- The derivative-product test examines the critical orbit only. -/
public theorem product_test (s : InfiniteReturns c) (p : 0 < δ)
    (h : ∀ A B C : ℝ, 1 ≤ A → 1 ≤ B → 1 ≤ C → ∃ K r : ℝ, 0 < K ∧ 0 < r ∧
      ∀ᶠ n in atTop, ‖critical n c‖ < r → ‖dyn c (n+1)‖ ≤ A → Shielded c n B →
        ∃ m ≤ n, (∀ j ≤ m, ‖critical n c‖ * upperProduct c (C*K*‖critical n c‖) j ≤ K) ∧
          (1+δ)*proximity c (n+1+m) ≤ proximity c (n-1)) : Ample c := by
  by_contra f
  obtain ⟨A,o,U⟩ := product_samples
  obtain ⟨B,C,b,v,W⟩ := U _ p
  obtain ⟨K,r,k,q,G⟩ := h A B C o b v
  obtain ⟨_,⟨d,y,x,J⟩,E⟩ := ((W c s f K r k q).and_eventually G).exists
  obtain ⟨m,l,e,w⟩ := E d y x
  exact (J m l e).not_ge w

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
