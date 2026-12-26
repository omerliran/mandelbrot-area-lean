module

public import MandelbrotArea.WindowLengthPiece
public import MandelbrotArea.WindowLengthCharge
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Exact decomposition of total width into retained and omitted lengths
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

namespace Layout

public theorem kept_open (S : Layout Idx) (i : Idx) : IsOpen (S.kept i) :=
  isOpen_iUnion fun _ => Entry.piece_open _ _

public theorem kept_in (S : Layout Idx) (i : Idx) :
    S.kept i ⊆ S.frame i (S.seam i) :=
  iUnion_subset fun _ => Entry.piece_in _ _

public theorem gap_meas (S : Layout Idx) (i : Idx) : MeasurableSet (S.gap i) :=
  MeasurableSet.diff measurableSet_Ico (S.kept_open i).measurableSet

public theorem gap_sum (S : Layout Idx) [Fintype (Lane S)] (i : Idx) :
    volume.real (S.gap i) + ∑ k : Lane S × Bool, volume.real ((Lane.station k).piece i)
      = S.width i := by
  have l : volume (S.frame i (S.seam i)) < ⊤ := measure_Ico_lt_top
  have e : volume.real (S.kept i) =
      ∑ k : Lane S × Bool, volume.real ((Lane.station k).piece i) :=
    measureReal_iUnion_fintype (Lane.pieces_apart S i)
      (fun k => ((Lane.station k).piece_open i).measurableSet)
      (fun k => ((measure_mono ((Lane.station k).piece_in i)).trans_lt l).ne)
  rw [gap,measureReal_sdiff (S.kept_in i) (S.kept_open i).measurableSet l.ne,
      ← e,sub_add_cancel,frame,Real.volume_real_Ico,add_sub_cancel_left,
      max_eq_left (S.width_pos i).le]

public theorem horizontal [Fintype Idx] (S : Layout Idx) [Fintype (Lane S)] :
    (∑ i, volume.real (S.gap i)) + 2 * (∑ j : Lane S, (j.rep.span - 2)) =
      ∑ i, S.width i := by
  rw [← Lane.both S,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => S.gap_sum i

end Layout

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
