import SJContext3

def SJGoal.premise3 : Prop :=
  (MeasureTheory.volume MandelbrotArea.M ≠ ⊤ ∧
  MandelbrotArea.Periods.RadialConvergence ∧
  MeasureTheory.volume.real MandelbrotArea.Periods.attracting =
    MeasureTheory.volume.real MandelbrotArea.M -
      MeasureTheory.volume.real MandelbrotArea.Periods.exceptional ∧
  HasSum (fun w : {z : ℂ | ‖z‖ = 1} ↦ MandelbrotArea.Periods.scaledRadial w.val)
    (-2 * (MeasureTheory.volume.real MandelbrotArea.Periods.attracting : ℂ)))
