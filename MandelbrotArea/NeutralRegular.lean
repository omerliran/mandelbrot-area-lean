module

public import MandelbrotArea.NeutralPoles
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Invertibility of the marked cycle equations at neutral multipliers

The residue calculation is the same as on the attracting side. Our
weighted exterior estimate now excludes a vanishing residue at a neutral
cycle, including irrational unit multipliers. The value 1 requires a
different local analysis.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {q n : ℕ} {c p b : ℂ}

public theorem Orbit.regular (h : Orbit c p (n+1)) (e : mulAt c p (n+1) ≠ 1) :
    Bijective (fderiv ℂ (cycleSystem n) (c,p)) := by
  obtain ⟨w,l,s⟩ := residue_solution e h.nonzero
  exact regular_with_residue e h.nonzero l s (fun z ↦ h.no_invariant w
    (balanced_transfer h.inside h.periodic (fun i _ ↦ avoids h.inside h.pos h.periodic i)
      h.nonzero l s z))

public theorem regular {x : ℂ × ℂ} (a : x.1 ∈ M)
    (s : cycleSystem n x = (0,b)) (t : ‖b‖ = 1) (l : b ≠ 1) :
    Bijective (fderiv ℂ (cycleSystem n) x) := by
  obtain ⟨c,p⟩ := x
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at s
  have m : mulAt c p (n+1) = b := s.2
  have h : Orbit c p (n+1) := ⟨a,Nat.succ_pos _,(state _ _ _).1.symm.trans s.1,m ▸ t⟩
  exact h.regular (m ▸ l)

end NeutralCycle

end
end MandelbrotArea.Periods
