module

public import MandelbrotArea.ForcedCrossingBasic
import MandelbrotArea.ForcedCrossingShort
import MandelbrotArea.SingleCutAway

/-!
# Every walk must visit the penultimate vertex of a shortest walk
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {A : Type*} {R : A → A → Prop} {f : A → A} {a y z : A} {n : ℕ}

/-- Reversing the prefix up to the previous vertex and then taking a
bypass would supply a diagonal shortening the last two steps. -/
public theorem MinimumSteps.last (h : MinimumSteps R a (n+1) z)
    (r : ∀ ⦃a c⦄, R a c → R c a) (d : Diagonals R f)
    (w : Steps R a n y) (e : R y z) : Compulsory R a z y := by
  refine ⟨(h.omit w (Nat.lt_succ_self n)).finish, ?_⟩
  intro bypass
  cases w with
  | refl => exact bypass.start rfl
  | next pre edge =>
    have avoid := (h.prev e).omit pre (Nat.lt_succ_self _)
    have ne := (h.omit pre (Nat.lt_succ_of_lt (Nat.lt_succ_self _))).finish
    have shortcut := (d edge e ne ((avoid.back r).trans bypass)).1
    exact (Nat.not_succ_le_self _) (h (pre.next shortcut))

end MandelbrotArea.Periods.Renorm.Coverage.Windows
