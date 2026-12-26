module

public import MandelbrotArea.CoreCutoffAssembly
import Mathlib.Tactic.Ring

/-!
# Summing the flux contributions of the lower half-cylinders
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {T : Set ℂ} {s : ℝ} {B₀ : ℂ → ℂ}

public theorem CutField.sum [Fintype Idx] {S : Layout Idx} (h : CutField S T s B₀)
    (a : Integrable (Faber.bar B₀)) (b : (∫ z, Faber.bar B₀ z) = 0) :
    (∫ z in S.core, Faber.bar B₀ z) = 2 * (π:ℂ) * (Fintype.card Idx:ℂ) := by
  have off (z : ℂ) (j : z ∉ S.region) : Faber.bar B₀ z = 0 := by
    simp [Faber.bar,(h.holes z j).fderiv_eq]
  have m (i : Idx) : MeasurableSet (S.lower i) := (S.lower_open i).measurableSet
  rw [Layout.core,setIntegral_sdiff (MeasurableSet.iUnion m) a.integrableOn
      (iUnion_subset S.lower_in),
    setIntegral_eq_integral_of_forall_compl_eq_zero off,b,
    integral_iUnion_fintype m S.separate (fun _ => a.integrableOn)]
  simp only [h.lower,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end MandelbrotArea.Periods.Renorm.Coverage.Surface
