module

public import MandelbrotArea.OmitBandBasic

/-!
# Exact area remaining after removing a prescribed family of middles
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type}

public theorem Layout.frame_volume (S : Layout Idx) (i : Idx) (R : Set (Lane S × Bool)) :
    MeasurableSet (S.freeFrame i R) ∧ volume (S.freeFrame i R) ≠ ⊤ ∧
      volume.real (S.freeFrame i R) = volume.real (S.rest i R) := by
  have m : MeasurableSet (S.rest i R) := MeasurableSet.diff measurableSet_Ico
    (isOpen_iUnion (fun k : ↥R => (Lane.station k.val).piece_open i)).measurableSet
  have l : volume (S.frame i (S.seam i)) < ⊤ := measure_Ico_lt_top
  have f : volume (S.rest i R) < ⊤ := (measure_mono sdiff_subset).trans_lt l
  have e : volume (S.freeFrame i R) = volume (S.rest i R) := strip_volume _
  exact ⟨(band_open 1).measurableSet.inter (Complex.continuous_re.measurable m),
    (e.trans_lt f).ne,congrArg ENNReal.toReal e⟩

public theorem Layout.rest_sum (S : Layout Idx) (i : Idx) (R : Set (Lane S × Bool)) [Fintype R] :
    volume.real (S.rest i R) + ∑ k : ↥R, volume.real ((Lane.station k.val).piece i) = S.width i := by
  let P (k : ↥R) := (Lane.station k.val).piece i
  have m (k : ↥R) : IsOpen (P k) := (Lane.station k.val).piece_open i
  have s (k : ↥R) : P k ⊆ S.frame i (S.seam i) := (Lane.station k.val).piece_in i
  have d : Pairwise (fun k l => Disjoint (P k) (P l)) :=
    fun _ _ n => Lane.pieces_apart S i (fun e => n (Subtype.ext e))
  have l : volume (S.frame i (S.seam i)) < ⊤ := measure_Ico_lt_top
  have e : volume.real (⋃ k, P k) = ∑ k, volume.real (P k) :=
    measureReal_iUnion_fintype d (fun k => (m k).measurableSet)
      (fun k => ((measure_mono (s k)).trans_lt l).ne)
  rw [rest,measureReal_sdiff (iUnion_subset s) (isOpen_iUnion m).measurableSet l.ne,
    e,sub_add_cancel,frame,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left (S.width_pos i).le]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
