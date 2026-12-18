import SJContext1

def SJGoal.parent : Prop :=
  (MeasureTheory.volume MandelbrotArea.M ≠ ⊤ ∧
  ∃ e : MandelbrotArea.ClosedForm, e.valid ∧
    e.value = ((MeasureTheory.volume.real MandelbrotArea.M : ℝ) : ℂ))
