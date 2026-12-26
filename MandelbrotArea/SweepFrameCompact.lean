module

public import MandelbrotArea.SweepFrameBasic

/-!
# Compact traces and a pole outside every closed strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Λ : Type} {M : Set ℂ} (W : Sweep Λ M)

public theorem Sweep.compact [Finite Λ] (h : IsCompact M) (b : I) :
    IsCompact (W.trace b) := by
  apply h.union
  exact isCompact_iUnion fun l =>
    isCompact_range ((W.cont l).comp (continuous_const.prodMk continuous_id'))

public theorem Sweep.bounded [Finite Λ] {K : Set ℂ} (h : IsCompact K) :
    ∃ a : ℝ, (a : ℂ) ∉ K ∧ ∀ l p, W.atPt l p ≠ (a : ℂ) := by
  have k : IsCompact (K ∪ ⋃ l, range (W.atPt l)) :=
    h.union (isCompact_iUnion fun l => isCompact_range (W.cont l))
  obtain ⟨R, d⟩ := k.isBounded.exists_norm_le
  obtain ⟨a, ha⟩ := exists_gt R
  have n : (a : ℂ) ∉ K ∪ ⋃ l, range (W.atPt l) := by
    intro m
    have e := d _ m
    rw [Complex.norm_real, Real.norm_eq_abs] at e
    exact ha.not_ge ((le_abs_self a).trans e)
  exact ⟨a, fun m => n (.inl m), fun l p e => n (.inr (mem_iUnion.mpr ⟨l,p,e⟩))⟩

public theorem Sweep.avoid (a : ℝ) (m : (a : ℂ) ∉ M)
    (q : ∀ l p, W.atPt l p ≠ (a : ℂ)) (b : I) : (a : ℂ) ∉ W.trace b := by
  intro h
  obtain ⟨l, t, _, e⟩ := W.trace_cases h m
  exact q l (b,t) e

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
