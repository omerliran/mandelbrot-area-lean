module

public import MandelbrotArea.RescaleCircuitChains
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
# Deep returns persist along any bounded connected corridor avoiding centers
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

namespace Circuit
open Span.Branch Powers
variable {C L : ℝ} {S : Set ℂ}

public theorem deep (l : 1 ≤ L) (b : 1 ≤ A) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ K : ℝ, 1 ≤ K → ∃ B : ℝ, 1 ≤ B ∧
      ∀ {c : ℂ} {n : ℕ} {D : ℝ} {S : Set ℂ}, c ∉ attracting → 0 < D →
      ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n B →
      IsPreconnected S → c ∈ S → S ⊆ closedBall c (L*D) →
      (∀ x ∈ S, clear x (8*D) (n+1)) →
      ∀ x ∈ S, Contacts.Deep x n K ∧ ‖dyn x (n+1)‖ ≤ T := by
  obtain ⟨m,G⟩ := reach L
  obtain ⟨V,v,H⟩ := chain l (by linarith only [b] : 1 ≤ 200*A) m
  have w : 1 ≤ V := by linarith
  refine ⟨2*V^2,by nlinarith only [w],?_⟩
  intro K k
  obtain ⟨U,u,F⟩ := H (K*V) (one_le_mul_of_one_le_of_one_le k w)
  refine ⟨max 8000 (100*U),by linarith only [le_max_left (8000:ℝ) (100*U)],?_⟩
  intro c n D S s d a h g e p q x y
  obtain ⟨z,j,_⟩ := Branch.mark s b a ((one_le_mul_of_one_le_of_one_le k w).trans u) h
  obtain ⟨t,o⟩ := F s d p q j (G g e y d p)
  constructor
  · intro i r
    linarith only [mul_le_mul_of_nonneg_left o.last (zero_le_one.trans k),o.earlier i r]
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  linarith only [mul_le_mul_of_nonneg_right o.last (norm_nonneg (dyn x n)),
    mul_le_mul_of_nonneg_left o.derivative (zero_le_one.trans w)]

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
