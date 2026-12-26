module

public import MandelbrotArea.AnnulusTurnMatch
public import MandelbrotArea.AnnulusTurnOut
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
# Annulus bound in a centered outer chart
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

/-- A genuine round annulus around just one hole controls its width.
Neither the annulus nor the disk chart is assumed to be a strip lift. -/
public theorem Layout.annular (S : Layout Idx) (i : Idx) (b : DiskMap g U)
    (e : S.chart i 0 = g 0) (v : U \ S.island i ⊆ S.region)
    (p : 0 < r) (l : r < 1) (q : S.island i ⊆ g '' closedBall 0 r) :
    annularHeight r * S.width i ≤ 1 := by
  obtain ⟨c,k,t⟩ := ring_data b p l q
  have m := k.mono_right v
  have a : S.island i ⊆ U :=
    q.trans ((image_mono (closedBall_subset_ball l)).trans b.bij.mapsTo.image_subset)
  obtain ⟨u,x,y⟩ := exists_between (annular_pos p l)
  have u₀ : u ∈ Ioo 0 (annularHeight r) := ⟨x,y⟩
  obtain ⟨z,w⟩ := ring_level p l u₀
  have one : S.OneTurn i (lap (ringMap g r) u) := by
    rw [ring_lap]
    apply S.ring_turn i b a e v (p.trans z) w
    intro j
    rw [← ring_lap]
    exact m (hline_in u₀ _)
  exact one.width u₀ c m t

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
