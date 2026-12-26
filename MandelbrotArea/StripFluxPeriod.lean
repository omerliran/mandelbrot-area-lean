module

public import MandelbrotArea.StripFluxBasic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Regularity and periodicity of the pulled-back field
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {z : ℂ}

public theorem Layout.pull_reg (S : Layout Idx) (i : Idx) (B : ℂ → ℂ)
    (a : ∀ z, ContDiffAt ℝ 1 B z) (j : z ∈ band 1) :
    ContDiffAt ℝ 1 (Faber.pull (S.strip i) B) z := by
  have h := S.strip_reg i z j
  have c : ContDiffAt ℝ 1 (S.strip i) z := h.contDiffAt.restrict_scalars ℝ
  exact ((a _).comp z c).mul (h.deriv.contDiffAt.restrict_scalars ℝ)

public theorem Layout.pull_step (S : Layout Idx) (i : Idx) (B : ℂ → ℂ) (j : z ∈ band 1) :
    Faber.pull (S.strip i) B (z + (S.width i:ℂ)) = Faber.pull (S.strip i) B z := by
  unfold Faber.pull strip width
  rw [(S.turn i).project_step S.cover j,(S.turn i).strip_step S.cover j]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
