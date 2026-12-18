module

public import MandelbrotArea.ReturnCharts
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Selecting the outermost point of the filled set

We need control at just one coordinate of the source disk. The
critical point lies in the filled set and so does its forward orbit.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Charts

variable {c : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ} (h : Charts c n U V φ ψ)
include h

public theorem farthest (p : 0 ∈ filled ((quad c)^[n+1]) U)
    (k : IsCompact (filled ((quad c)^[n+1]) U)) :
    ∃ z ∈ disk, φ z ∈ filled ((quad c)^[n+1]) U ∧
      IsMaxOn (fun x ↦ ‖x‖) (filled ((quad c)^[n+1]) U) (φ z) ∧
      ‖critical n c‖ ≤ ‖φ z‖ ∧ ‖(quad c)^[n+1] (φ z)‖ ≤ ‖φ z‖ := by
  let f := (quad c)^[n+1]
  obtain ⟨x,hx,m⟩ := k.exists_isMaxOn ⟨0,p⟩ continuous_norm.continuousOn
  have inv : MapsTo f (filled f U) (filled f U) :=
    fun _ h i ↦ by rw [← iterate_succ_apply]; exact h (i+1)
  have a : ‖critical n c‖ ≤ ‖x‖ := by rw [← zero_start]; exact m (inv p)
  have b : ‖f x‖ ≤ ‖x‖ := m (inv hx)
  obtain ⟨z,l,rfl⟩ := h.source.bij.surjOn (show x ∈ U from hx 0)
  exact ⟨z,l,hx,m,a,b⟩

end Charts

end
end MandelbrotArea.Periods.Renorm
