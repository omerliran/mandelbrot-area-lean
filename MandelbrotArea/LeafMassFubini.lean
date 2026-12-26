module

public import MandelbrotArea.LeafMassBasic

/-!
# Slicing the area integral along almost every vertical leaf
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {J : Set ℝ}

public theorem leaf_fubini {u : ℝ × ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (i : Integrable u ((volume.restrict J).prod (volume.restrict (Ioo (0:ℝ) 1))))
    (e : ∀ s, ∀ t ∈ Ioo (0:ℝ) 1, W s t = u (s,t)) :
    (∀ᵐ s ∂volume.restrict J, IntegrableOn (W s) (Ioo (0:ℝ) 1)) ∧
    IntegrableOn (fun s => ∫ t in Ioo (0:ℝ) 1, W s t) J ∧
    (∫ s in J, ∫ t in Ioo (0:ℝ) 1, W s t) =
      ∫ q, u q ∂(volume.restrict J).prod (volume.restrict (Ioo (0:ℝ) 1)) := by
  have eq (s : ℝ) : W s =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun t => u (s,t) :=
    (ae_restrict_mem measurableSet_Ioo).mono (e s)
  have rows : (fun s => ∫ t in Ioo (0:ℝ) 1, W s t) =
      (fun s => ∫ t in Ioo (0:ℝ) 1, u (s,t)) :=
    funext fun s => integral_congr_ae (eq s)
  rw [rows]
  exact ⟨i.prod_right_ae.mono (fun s h => h.congr (eq s).symm),
    i.integral_prod_left,(integral_prod _ i).symm⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
