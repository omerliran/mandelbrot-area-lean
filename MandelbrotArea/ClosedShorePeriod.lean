module

public import MandelbrotArea.ShoreChartSegment
public import MandelbrotArea.ShoreChartFixed
import Mathlib.Tactic.NormNum

/-!
# Four period shifts still act nontrivially on the boundary arc
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {P C u : ℂ → ℂ} {R ε : ℝ}

public theorem EndLift.shift_four (d : EndLift P C ε u) (k : Port U C R ε)
    (p : Projection U P) (o : IsOpen U) :
    ∃ g : ℂ → ℂ, ClosedDeck P g ∧ g '' shore u = shore u ∧
      ¬ EqOn ((g ∘ g) ∘ (g ∘ g)) id (closedBall 0 1) := by
  obtain ⟨g,w,e,_,move⟩ := d.period k p o 1
  refine ⟨g,w,e,?_⟩
  intro fixed
  have line (n : ℕ) : (n:ℂ) ∈ axis := by simp [axis]
  have step (n : ℕ) : g (u (n:ℂ)) = u ((n+1:ℕ):ℂ) := by
    simpa using move _ (line n)
  have start := mem_closedBall_zero_iff.mpr (d.unit _ (line 0)).le
  have eq := fixed start
  rw [comp_apply,comp_apply,comp_apply,id_eq,step 0,step 1,step 2,step 3] at eq
  have bad := d.axis_inj k p (line 4) (line 0) eq
  norm_num at bad

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
