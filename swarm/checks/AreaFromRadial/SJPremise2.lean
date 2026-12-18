import SJContext3

def SJGoal.premise2 : Prop :=
  (MandelbrotArea.Periods.RadialConvergence ∧
  ∃ e : MandelbrotArea.ClosedForm, e.valid ∧
    HasSum (fun w : {z : ℂ | ‖z‖ = 1} ↦ MandelbrotArea.Periods.scaledRadial w.val) e.value)
