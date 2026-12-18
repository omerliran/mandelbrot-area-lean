module

public import MandelbrotArea.LocalCubicTargetRun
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
# Coverage from a failure of short repetitions at gains
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

open Punctures Contacts
variable {α δ ε η : ℝ}

public theorem coverage (s : c ∈ exceptional) (p : 0 < δ)
    (a : 0 < A) (e : 0 < ε) (v : 0 < q) (z : 0 < N)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ gain c n ∧
      ¬Initial c n q ε ∧ ¬Run c n q N ε) : Ample c := by
  by_contra u
  obtain ⟨n,⟨x,y,t,w⟩,j⟩ := (h.and_eventually (runs s u p a e v z)).exists
  exact (j x y).elim t w

public theorem one_step (s : c ∈ exceptional) (p : 0 < δ)
    (a : 0 < A) (e : 0 < ε) (v : 0 < q)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ gain c n ∧
      ¬Initial c n q ε ∧ ¬Repeat c n q ε) : Ample c := by
  refine coverage s p a e v (N:=1) one_pos (h.mono ?_)
  rintro n ⟨x,y,t,w⟩
  refine ⟨x,y,t,?_⟩
  rintro ⟨k,j,l,f⟩
  exact w ⟨k,j,by simpa only [mul_one] using l,by simpa only [one_mul] using f 1 le_rfl⟩

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
