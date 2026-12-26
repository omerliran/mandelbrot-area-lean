module

public import MandelbrotArea.AnnulusTurnExp
public import MandelbrotArea.AnnulusTurnFill
public import MandelbrotArea.AnnulusTurnLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# One turn of an outer disk chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U K : Set ℂ}
  {f g F P C : ℂ → ℂ} {h s t p r : ℝ} {x y z : ℂ}
  {γ β : I → ℂ} {H : I × I → ℂ}

/-- A circle in an outer disk chart is one turn whenever the chart
shares the center, encloses the prescribed hole and meets no other hole.
The circle itself must stay in the exterior. -/
public theorem Layout.ring_turn (S : Layout Idx) (i : Idx) (b : DiskMap g U)
    (m : S.island i ⊆ U) (e : S.chart i 0 = g 0)
    (v : U \ S.island i ⊆ S.region)
    (p : 0 < r) (l : r < 1) (w : ∀ u, turnAt g r u ∈ S.region) :
    S.OneTurn i (turnAt g r) := by
  obtain ⟨t,A,a,c,n,d,z⟩ := S.collar_log i b m e
  have openU : IsOpen U := by
    rw [← b.bij.image_eq]
    exact b.openImage _ isOpen_ball Subset.rfl
  let B : I → ℂ := fun _ => (Real.log r:ℂ)
  have q : ∀ u, (B u).re < 0 := fun _ => by
    simpa only [B,Complex.ofReal_re] using Real.log_neg p l
  obtain ⟨H,y,k,s,t₀,h⟩ := between_turns c (B := B) continuous_const n q d rfl
  have f : Continuous (g ∘ H) :=
    b.analytic.continuousOn.comp_continuous y (fun j => (k j).1)
  refine (S.collar_turn i a).clear openU m v f ?_ ?_ ?_ ?_ w
  · exact fun j => ⟨b.bij.mapsTo (k j).1,
      fun ex => (k j).2 (b.bij.injOn (k j).1 center_disk (ex.trans e))⟩
  · intro u
    rw [comp_apply,s,z]
  · intro u
    rw [comp_apply,t₀,show B u = (Real.log r:ℂ) from rfl,← Complex.ofReal_exp,Real.exp_log p,mul_comm]
    rfl
  exact fun t => congrArg g (h t)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
