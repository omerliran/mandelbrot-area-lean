module

public import MandelbrotArea.RescaleCircuitEnclosed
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
# An enclosed center at any scale gives a coverage test at deep returns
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

/-- All centers of period at most n+1 are avoided by the filled set.
There is no hypothesis on the number of centers outside the corridor. -/
public theorem excluded (l : 1 ≤ L) (b : 1 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n B →
      ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
        c ∈ S → S ⊆ closedBall c (L*D) → (∀ y ∈ S, clear y (8*D) (n+1)) →
        ∀ x ∈ solid S, ∀ i ≤ n, critical i x ≠ 0 := by
  obtain ⟨T,t,j⟩ := deep l b
  obtain ⟨B,a,e⟩ := j 2 (by norm_num)
  refine ⟨B,a,?_⟩
  intro c s f
  filter_upwards [late_center f (mul_pos (one_pos.trans_le l) (one_pos.trans_le t))] with n h
  intro m q D S p k g r u w x y i d z
  have M := contact p k l u t w (e s p m q g r u w) y d z
  exact (h le_rfl M.2.1).not_ge M.2.2

public theorem coverage (s : c ∉ attracting) (l : 1 ≤ L) (b : 1 ≤ A)
    (h : ∀ B : ℝ, 1 ≤ B → ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ Contacts.Deep c n B ∧
      ∃ (D : ℝ) (S : Set ℂ), 0 < D ∧ IsCompact S ∧ IsPreconnected S ∧
        c ∈ S ∧ S ⊆ closedBall c (L*D) ∧ (∀ y ∈ S, clear y (8*D) (n+1)) ∧
        ∃ x ∈ solid S, ∃ i ≤ n, critical i x = 0) :
    Ample c := by
  by_contra f
  obtain ⟨B,a,e⟩ := excluded l b
  obtain ⟨n,⟨t,g,D,S,p,k,d,r,u,w,x,y,i,o,z⟩,j⟩ := ((h B a).and_eventually (e s f)).exists
  exact j t g p k d r u w x y i o z

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
