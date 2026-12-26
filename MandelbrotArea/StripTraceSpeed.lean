module

public import MandelbrotArea.StripTraceBasic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.Constructions

/-!
# Speed of a lifted physical curve in a regular test chart
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {H : ℂ → ℂ} {F Z : ℝ → ℂ} {V : ℂ → ℝ} {A : Set ℂ} {J : Set ℝ} {t : ℝ}

public theorem StripTrace.speed (h : StripTrace H A F Z J) (o : IsOpen J)
    (p : StripTest H A V) (f : AnalyticOnNhd ℝ F J) (u : t ∈ J) (l : Z t ∈ A) :
    AnalyticAt ℝ Z t ∧ ‖deriv Z t‖ ^ 2 ≤ leafEnergy V F t := by
  have a := p.regular _ l
  have n := p.ne l
  have c := h.cont.continuousAt (o.mem_nhds u)
  have e : F =ᶠ[𝓝 t] H ∘ Z := (o.eventually_mem u).mono fun s m => h.along s m
  have b : AnalyticAt ℝ Z t := by
    have g := (a.analyticAt_localInverse n).restrictScalars (𝕜 := ℝ)
    apply (g.comp_of_eq (f t u) (h.along t u)).congr
    filter_upwards [e,c.eventually (a.hasStrictDerivAt.eventually_left_inverse n)] with s y k
    rw [comp_apply,y]
    exact k
  refine ⟨b,?_⟩
  have d := (a.differentiableAt.hasDerivAt.scomp t b.differentiableAt.hasDerivAt).congr_of_eventuallyEq e
  have m := mul_le_mul_of_nonneg_right (p.major _ l) (sq_nonneg ‖deriv Z t‖)
  rw [one_mul] at m
  rw [leafEnergy,h.along t u,d.deriv,norm_smul,mul_pow,mul_comm (‖deriv Z t‖ ^ 2),← mul_assoc]
  exact m

end MandelbrotArea.Periods.Renorm.Coverage.Surface
