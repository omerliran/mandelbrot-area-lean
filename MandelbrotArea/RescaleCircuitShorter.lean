module

public import MandelbrotArea.RescaleCircuitClear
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
# Only shorter centers can obstruct the enclosed-center criterion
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

/-- A connected set can be tested using clearance only up to period n.
After filling, even the centers of period n+1 are excluded. -/
public theorem shorter (l : 1 ≤ L) (b : 1 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n B →
      ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
        c ∈ S → S ⊆ closedBall c (L*D) → (∀ y ∈ S, clear y D n) →
        ∀ x ∈ solid S, ∀ i ≤ n, critical i x ≠ 0 := by
  let K := 16*Route.reach
  have k : 1 ≤ K := by unfold K; linarith only [Route.reach_large]
  have v := one_le_mul_of_one_le_of_one_le l k
  obtain ⟨B,u,Y⟩ := enlarge v b
  obtain ⟨C,_,Z⟩ := excluded (by linarith only [v] : 1 ≤ 8*(L*K)) b
  refine ⟨max B C,u.trans (le_max_left _ _),?_⟩
  intro c s f
  filter_upwards [Y s f,Z s.2 f] with n j g
  intro a h D S p i t o m r
  have q := one_pos.trans_le k
  have d : 0 < D/K := by positivity
  have E : L*K*(D/K) = L*D := by rw [mul_assoc,mul_div_cancel₀ _ q.ne']
  have T := j a (weaker h (le_max_left _ _)) d t o (by rwa [E])
    (by rw [show width (D/K) = D by unfold width K; field_simp [Route.reach_pos.ne'];ring]; exact r)
  apply g a (weaker h (le_max_right _ _)) (by positivity : 0 < D/K/8) i t o
  · rw [show 8*(L*K)*(D/K/8) = L*K*(D/K) by ring,E]
    exact m
  rw [mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  exact T

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
