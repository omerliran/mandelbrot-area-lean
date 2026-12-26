module

public import MandelbrotArea.RailRootBasic

/-!
# Choosing the terminal square root sign along a rail
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {A B : Set ℂ} {a : ℂ} {f g : ℂ → ℂ} {γ : C(I,ℂ)}

public theorem Rail.switch (h : Rail A B γ) (u : BranchOn a A f) (v : BranchOn a B g)
    (m : ∀ t, γ t ≠ a) (n : ¬ positiveStep a f g γ) :
    positiveStep a f (fun z => -g z) γ := by
  obtain ⟨y,s⟩ := rootStep_lift m (u.sq _ h.start)
  have e : y ^ 2 = g (γ 1) ^ 2 := s.right.trans (v.sq _ h.finish).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with rfl | rfl
  · exact (n s).elim
  · exact s

end MandelbrotArea.Periods.Renorm.Coverage.Surface
