import SJStatement
/- A conditional reduction of the area problem.
   Premise 1 is nullity of the nonattracting locus.
   Premise 2 supplies a finite closed form for the signed sum of radial limits.
   Premise 3 is the proved radial identity. -/
namespace MandelbrotArea
open MeasureTheory Periods

theorem areaFromRadial : SJGoal.stmt := by
  intro he hr hsum
  obtain ⟨hfin,_,harea,hsigned⟩ := hsum
  obtain ⟨_,e,hvalid,hvalue⟩ := hr
  change volume exceptional = 0 at he
  have hz : volume.real exceptional = 0 := by simp [measureReal_def,he]
  rw [hz,sub_zero] at harea
  have eq := hvalue.unique hsigned
  refine ⟨hfin, .div e (.rational (-2)), ?_, ?_⟩
  · simp [ClosedForm.valid, ClosedForm.value, hvalid]
  · simp only [ClosedForm.value,eq,harea]
    push_cast
    ring
end MandelbrotArea

theorem SJGoal.check : SJGoal.stmt := MandelbrotArea.areaFromRadial
