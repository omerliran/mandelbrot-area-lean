module

public import MandelbrotArea.LeafMassBasic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Analytic.Constructions

/-!
# Analytic vertical leaves and their physical energy
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {t : ℝ}

public theorem Passage.leaf_reg (E : Passage S) (s : ℝ) :
    AnalyticOnNhd ℝ (E.leaf s) (Ioo 0 1) := by
  intro t p
  have c : AnalyticAt ℝ (fun u : ℝ => xy (s,u)) t :=
    (analyticAt_const (v := (s:ℂ))).add
      ((Complex.ofRealCLM.analyticAt t).mul (analyticAt_const (v := Complex.I)))
  exact ((E.start.reg _ (hline_in p s)).restrictScalars (𝕜 := ℝ)).comp
    (f := fun u : ℝ => xy (s,u)) c

public theorem Passage.leaf_energy (E : Passage S) (s : ℝ) (V : ℂ → ℝ)
    (p : t ∈ Ioo (0:ℝ) 1) :
    leafEnergy V (E.leaf s) t = areaPull E.start.chart V (xy (s,t)) := by
  have d : HasDerivAt (fun u : ℝ => xy (s,u)) Complex.I t := by
    simpa [xy,hline] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (s:ℂ)
  have l : HasDerivAt (E.leaf s) (Complex.I • deriv E.start.chart (xy (s,t))) t :=
    (E.start.reg _ (hline_in p s)).differentiableAt.hasDerivAt.scomp t d
  rw [leafEnergy,l.deriv,norm_smul,Complex.norm_I,one_mul,mul_comm]
  rfl

end MandelbrotArea.Periods.Renorm.Coverage.Surface
