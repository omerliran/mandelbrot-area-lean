module

public import MandelbrotArea.LocalCubicTail
public import MandelbrotArea.RimReturnGapSubperiodShort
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
# Many visits in a derivative-dependent final interval or after a fixed gain
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

open Punctures.Contacts

/-- The common radius factor is independent of the fraction of time.
The time bound tends to zero relative to the period as the derivative
does, for every fixed number of requested visits. -/
public theorem weak (m : ℕ) (b : 1 ≤ B) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      Gap.Shielded c n B → 4096*(m:ℝ)^3*‖dyn c (n+1)‖ < 1 →
      ∃ j ≤ n, ‖critical j c‖ < 16*‖critical n c‖ ∧
        (∀ i < j, 16*‖critical n c‖ ≤ ‖critical i c‖) ∧
        share (j+1) (n+1)^3 ≤ 4096*‖dyn c (n+1)‖ ∧ ∃ I, Tail c n j m T I := by
  obtain ⟨T,t,H⟩ := repeated m b (by norm_num : (1:ℝ) ≤ 16)
  refine ⟨T,t,?_⟩
  intro c n s h v
  obtain ⟨j,l,a,v₀,q⟩ := initial (no_short_of_out s _)
  refine ⟨j,l,a,v₀,q,H s h ?_ a.le⟩
  by_contra! e
  have W : 1 ≤ share (j+1) (n+1)*(m:ℝ) := by
    unfold share
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast (show n+1 ≤ m*(j+1) from e)
  have G := one_le_pow₀ W (n:=3)
  rw [mul_pow] at G
  linarith only [G,v,mul_le_mul_of_nonneg_right q (show 0 ≤ (m:ℝ)^3 by positivity)]

public theorem gains (m q : ℕ) (b : 1 ≤ B) {δ : ℝ} (a : 0 < δ) (v : 0 < k) :
    ∃ C T ε : ℝ, 1 ≤ C ∧ 1 ≤ T ∧ 0 < ε ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B →
        (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ j < n, q*(m*(j+1)) ≤ n ∧ ‖critical j c‖ ≤ C*‖critical n c‖ ∧
          ε ≤ ‖dyn c (j+1)‖ ∧ ∃ I, Tail c n j m T I := by
  obtain ⟨C,ε,u,e,G⟩ := Gap.Subperiod.short ((q+1)*m+1) b a v
  obtain ⟨T,t,H⟩ := repeated m b u
  refine ⟨C,T,ε,u,t,e,?_⟩
  intro c s f
  filter_upwards [G s f] with n J
  intro h p
  obtain ⟨j,l,y,w,d⟩ := J h p
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.succ_mul] at l
  exact ⟨j,y,by omega,w,d,H s h (by omega) w⟩

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
