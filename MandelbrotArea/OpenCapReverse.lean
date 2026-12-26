module

public import MandelbrotArea.OpenCapBasic

/-!
# Reversing caps and marked path homotopies
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U : Set ℂ} {x : ℂ} {γ η : C(I,ℂ)}

public theorem backPath_zero (γ : C(I,ℂ)) : backPath γ 0 = γ 1 :=
  congrArg γ unitInterval.symm_zero

public theorem backPath_one (γ : C(I,ℂ)) : backPath γ 1 = γ 0 :=
  congrArg γ unitInterval.symm_one

public theorem backPath_back (γ : C(I,ℂ)) : backPath (backPath γ) = γ :=
  ContinuousMap.ext fun t => congrArg γ (unitInterval.symm_symm t)

public theorem backPath_same (h : Same M γ η) : Same M (backPath γ) (backPath η) := by
  obtain ⟨F,c,a,b,l,r,k⟩ := h.square
  refine same_square (fun q => F (q.1,unitInterval.symm q.2))
    (c.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))
    (fun t => a (unitInterval.symm t)) (fun t => b (unitInterval.symm t)) ?_ ?_ ?_
  · intro t
    rw [unitInterval.symm_zero,r,backPath_zero]
  · intro t
    rw [unitInterval.symm_one,l,backPath_one]
  · exact fun q u v => k (q.1,unitInterval.symm q.2)
      (mt unitInterval.symm_eq_zero.mp v) (mt unitInterval.symm_eq_one.mp u)

public theorem OpenCap.rev_miss (h : OpenCap M U x γ) (t : I) (p : t ≠ 1) : backPath γ t ∉ M :=
  h.miss (unitInterval.symm t) (mt unitInterval.symm_eq_zero.mp p)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
