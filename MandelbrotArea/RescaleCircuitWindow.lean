module

public import MandelbrotArea.RescaleCircuitCost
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
# Excluding centers through any fixed number of returns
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

public theorem window (l : 1 ≤ L) (b : 1 ≤ A) (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n B →
      ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
        c ∈ S → S ⊆ closedBall c (L*D) → (∀ y ∈ S, clear y (9*D) (n+1)) →
        ∀ x ∈ solid S, ∀ i < k*(n+1), critical i x ≠ 0 := by
  obtain ⟨U,u,G⟩ := extend l b
  obtain ⟨K,T,v,t,F⟩ := fixed_multiples k u
  obtain ⟨B,a,E⟩ := G K v
  obtain ⟨C,_,J⟩ := excluded l b
  refine ⟨max B C,a.trans (le_max_left _ _),?_⟩
  intro c s f
  filter_upwards [late_center f (mul_pos (one_pos.trans_le l) (one_pos.trans_le t)),J s f]
    with n Z X
  intro m h D S p g j y q r x o i w e
  have H := E s p m (weaker h (le_max_left _ _)) j y q r
  have V := X m (weaker h (le_max_right _ _)) p g j y q
    (fun a z t d ↦ r a z t (ball_subset_ball (by linarith only [p]) d))
  have W := block p g v t H r V o (fun {a} ↦ F (c:=a)) u w e
  obtain ⟨i',_,d,z⟩ := cost p l t (centered p q l o) e W
  exact (Z (le_of_not_gt (fun t ↦ V x o i' t.le d.hit)) d).not_ge z

/-- Only periods strictly less than the reference return p=n+1 are
checked in the neighborhood of S. The filled set avoids all centers
through period k*p for any fixed k, at sufficiently deep late returns. -/
public theorem multiples (l : 1 ≤ L) (b : 1 ≤ A) (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n B →
      ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
        c ∈ S → S ⊆ closedBall c (L*D) → (∀ y ∈ S, clear y D n) →
        ∀ x ∈ solid S, ∀ i < k*(n+1), critical i x ≠ 0 := by
  let M := 16*Route.reach
  have t : 1 ≤ M := by unfold M; linarith only [Route.reach_large]
  have v := one_le_mul_of_one_le_of_one_le l t
  obtain ⟨B,u,Y⟩ := enlarge v b
  obtain ⟨C,_,Z⟩ := window (by linarith only [v] : 1 ≤ 9*(L*M)) b k
  refine ⟨max B C,u.trans (le_max_left _ _),?_⟩
  intro c s f
  filter_upwards [Y s f,Z s.2 f] with n j g
  intro a h D S p i w o m r
  have q := one_pos.trans_le t
  have d : 0 < D/M := by positivity
  have E : L*M*(D/M) = L*D := by rw [mul_assoc,mul_div_cancel₀ _ q.ne']
  have T := j a (weaker h (le_max_left _ _)) d w o (by rwa [E])
    (by rw [show width (D/M) = D by unfold width M; field_simp [Route.reach_pos.ne'];ring]; exact r)
  apply g a (weaker h (le_max_right _ _)) (by positivity : 0 < D/M/9) i w o
  · rw [show 9*(L*M)*(D/M/9) = L*M*(D/M) by ring,E]
    exact m
  rw [mul_div_cancel₀ _ (by norm_num : (9:ℝ) ≠ 0)]
  exact T

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
