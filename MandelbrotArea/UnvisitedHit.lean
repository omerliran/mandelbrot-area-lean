module

public import MandelbrotArea.UnvisitedBasic

/-!
# Endpoint avoidance and the marks reached by matching words
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {D : ℂ → Set ℂ} {K M N : Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω ω' : List C(I,ℂ)}

public theorem AvoidDisks.ends (s : AvoidDisks K D L α β)
    (v : PhysicalWord f p cL α a β b ω) : a ∉ K ∧ b ∉ K := by
  obtain ⟨u,w,h⟩ := v.ends
  exact ⟨fun i => s α (left_mem_Icc.mpr h) a i u.point,
    fun j => s β (right_mem_Icc.mpr h) b j w.point⟩

public theorem MatchWord.reached (m : MatchWord M ω ω') (b : ℂ) :
    reachedMarks ω b = reachedMarks ω' b := by
  rw [reachedMarks, reachedMarks, m.stop.2.1]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
