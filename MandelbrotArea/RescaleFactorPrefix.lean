module

public import MandelbrotArea.RescaleFactorChoice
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
# A smaller return bound at the last completed multiple of the period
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

namespace Factor
open Ramified.Landing.FullPull.Gap Span.Barrier
variable {C L : ℝ} {S : Set ℂ}

public theorem prefix_bound (l : 1 ≤ L) (b : 1 ≤ B) :
    ∃ A : ℝ, B ≤ A ∧ ∀ {c a : ℂ} {n i j : ℕ} {D : ℝ} {S : Set ℂ},
      c ∉ attracting → 0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S →
      IsCompact S → c ∈ S → (∀ y ∈ S, clear y (4*D) (n+1)) → Shielded c n B →
      a ∈ solid (band S D) → n = j+1+i → critical j a = 0 →
      (∀ x ∈ solid (band S D), ∀ m ≤ i, critical m x ≠ 0) →
      AtScale c j n A := by
  have f : 1 ≤ L+1 := by linarith only [l]
  obtain ⟨C,w,E⟩ := choice l b
  obtain ⟨T,t,F⟩ := reach f b
  have r := b.trans t
  let U := 1+T*(32*(L+1+1)*10^121)
  have u : 1 ≤ U := le_add_of_nonneg_right (by positivity)
  obtain ⟨V,_,G⟩ := reach f (one_le_mul_of_one_le_of_one_le
    (show 1 ≤ 1+2*U by linarith only [u]) w)
  refine ⟨max B V,le_max_left _ _,?_⟩
  rintro c a n i j D S s p z g m y R h o rfl e X
  have d : i ≤ j+1+i := by omega
  have Y : critical (j+1+i) a = critical i a := by
    rw [critical_eq,Nat.add_comm,iterate_add_apply,← critical_eq (j+1)]
    rw [show critical (j+1) a = a by simp [critical,e],← critical_eq]
  obtain ⟨Z,v,a',K⟩ := E s p z g m y R h o d Y X
  have A := band_radius z
  have M := band_connected g D
  have P := band_clear R
  have Q := contains p y
  have N (x) (t : x ∈ band S D) :
      ‖critical (j+1+i) x‖ ≤ U*‖critical i x‖ := by
    have C : clear x D (j+1+i+1) :=
      fun u o ↦ P x t u (ball_subset_ball (by linarith only [p]) o)
    exact Span.Barrier.compare s p f (by rw [dist_comm];exact mem_closedBall.mp (A t))
      C r (F s p A M P le_rfl Q t (shield h)) d
  obtain ⟨x,W,J⟩ := small (band_compact m D) o e X v a' N
  apply increase _ (le_max_right _ _)
  apply G s p A M P (by omega : j ≤ j+1+i) W Q
  intro u' t'
  rw [mul_assoc]
  exact J.trans (mul_le_mul_of_nonneg_left (K x W _ t') (by positivity))

end Factor

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
