module

public import MandelbrotArea.WideBandInject
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Disjoint full rectangles realize the estimated transverse mass
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}
  {U W : Set ℂ} {f : ℂ → ℂ} {Λ : Type}
  {i j : Idx} {g : ℂ → ℂ} {n : ℤ}
  {k l : Lane S × Bool} {A B : Entry S}
  {G : Passage S}

namespace Passage

public theorem rectangle_meas (E : Passage S) : MeasurableSet E.rectangle :=
  (band_open 1).measurableSet.inter (Complex.continuous_re.measurable measurableSet_Ioo)

public theorem rectangle_volume (d : 2 < E.span) :
    volume.real E.rectangle = E.span - 2 := by
  have h : E.rectangle = Complex.measurableEquivRealProd ⁻¹' (E.middle ×ˢ Ioo 0 1) := by
    ext z
    exact and_comm
  rw [h,measureReal_def,← MeasurableEquiv.map_apply,
    Complex.volume_preserving_equiv_real_prod.map_eq,Measure.volume_eq_prod,Measure.prod_prod,
    ENNReal.toReal_mul,← measureReal_def,← measureReal_def,middle,
    Real.volume_real_Ioo,Real.volume_real_Ioo]
  rw [span_log] at d ⊢
  rw [max_eq_left (by linarith only [d])]
  norm_num
  ring

end Passage

public theorem Lane.padded_disjoint (S : Layout Idx) :
    Pairwise fun a b : Lane S =>
      Disjoint (a.rep.start.chart '' a.rep.padded) (b.rep.start.chart '' b.rep.padded) :=
  fun _ _ d => Passage.padded_apart (separate S d)

public theorem Lane.rectangles [Fintype Idx] (S : Layout Idx) [Fintype (Lane S)] :
    (∀ i : Lane S, InjOn i.rep.start.chart i.rep.rectangle) ∧
    (Pairwise fun a b : Lane S =>
      Disjoint (a.rep.start.chart '' a.rep.rectangle) (b.rep.start.chart '' b.rep.rectangle)) ∧
    (∑ i, S.width i) / 2 - 2 * Real.exp π * Fintype.card Idx ≤
      ∑ j : Lane S, volume.real j.rep.rectangle := by
  refine ⟨fun i => i.rep.rectangle_inj,
    fun _ _ d => Passage.rectangle_apart (separate S d),?_⟩
  simpa only [fun j : Lane S => Passage.rectangle_volume j.long] using S.retained

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
