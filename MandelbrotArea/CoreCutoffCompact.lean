module

public import MandelbrotArea.CoreCutoffAssembly
import MandelbrotArea.FaberBoundary

/-!
# Integrability and zero total flux of the cutoff field
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {T : Set ℂ} {s : ℝ} {B₀ : ℂ → ℂ}

public theorem CutField.total {S : Layout Idx} (h : CutField S T s B₀) :
    Integrable (Faber.bar B₀) ∧ (∫ z, Faber.bar B₀ z) = 0 := by
  obtain ⟨R,p,b⟩ := h.outside
  refine ⟨?_, Faber.zero h.smooth p b⟩
  have c : Continuous (Faber.bar B₀) :=
    continuous_iff_continuousAt.mpr fun z => Faber.bar_cont (h.smooth z)
  apply c.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) R)
  intro z j
  rw [mem_closedBall_zero_iff]
  by_contra! e
  have q : B₀ =ᶠ[𝓝 z] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds e)).mono fun w l => b w l.le
  apply j
  simp [Faber.bar, q.fderiv_eq]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
