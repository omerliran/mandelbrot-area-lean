module

public import MandelbrotArea.RescaleRecordContact
public import MandelbrotArea.RescaleAligned
public import MandelbrotArea.RescaleQuiet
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
# Coverage from gains at shifted derivative records
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts

/-- The gain immediately preceding a derivative record also
vanishes in the absence of coverage. -/
public theorem quiet_before (s : c ∈ exceptional) (g : ¬Ample c) (a : 1 ≤ A) (p : 0 < δ) :
    ∀ᶠ n in atTop, Low c A (n+1) → gain c n < δ := by
  obtain ⟨K,k,t⟩ := forced_marked p
  obtain ⟨M,o,h⟩ := Growth.isolated (travelCost δ) k a
  filter_upwards [t s g (one_pos.trans_le a) o] with n v
  intro l
  by_contra! u
  obtain ⟨R,r,D,e,w,m,x⟩ := v l.bounded u
  exact h (fun _ _ b ↦ s.2 (mem_iUnion.mpr ⟨_,b⟩)) l w m e x

public theorem shifted_quiet (s : c ∈ exceptional) (g : ¬Ample c)
    (a : 1 ≤ A) (p : 0 < δ) (m : ℕ) :
    ∀ᶠ n in atTop, Low c A (n+1) → ∀ h ≤ m, gain c (n+h) < δ := by
  obtain ⟨N,b⟩ := eventually_atTop.mp (quiet s g a p m)
  filter_upwards [quiet_before s g a p,eventually_ge_atTop N] with n v t
  intro l h x
  cases h with
  | zero => exact v l
  | succ h =>
    rw [show n+h.succ=n+1+h by omega]
    exact b (n+1) (by omega) l h (by omega)

/-- Coverage from gains on a bounded forward block, allowing the
last step into a record as well as every step after it. -/
public theorem shifted_coverage (s : c ∈ exceptional) (a : 1 ≤ A) (p : 0 < δ) (m : ℕ)
    (u : ∃ᶠ n in atTop, Low c A (n+1) ∧ ∃ h ≤ m, δ ≤ gain c (n+h)) : Ample c := by
  by_contra g
  obtain ⟨_,⟨x,h,y,z⟩,t⟩ := (u.and_eventually (shifted_quiet s g a p m)).exists
  exact z.not_gt (t x h y)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
