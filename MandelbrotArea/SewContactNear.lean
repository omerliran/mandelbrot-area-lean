module

public import MandelbrotArea.SewContactBasic

/-!
# All sufficiently short pieces at one forgotten mark contract
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {L : ℝ → ℂ} {a : ℂ}

public theorem DiskFrames.contract_near (f : DiskFrames N D χ) (p : M ⊆ N)
    (cL : ContinuousOn L (Icc 0 1)) (k : M.Finite)
    (v : a ∈ M) (i : K ⊆ M) (na : a ∉ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t : ℝ, ∀ h : CutPiece K M D L s t a a, t-s < ε →
      Same K (h.path cL f p i) (ContinuousMap.const I a) := by
  obtain ⟨_, _, d⟩ := (f.layer.mono p).collar k v
  obtain ⟨ε, pos, short⟩ := d.short (f.layer.pointed a (p v)).compact cL
  refine ⟨ε, pos, fun s t h near => d.contract_inside h i na ?_⟩
  exact short s t h.left.time.1 h.le h.right.time.2 h.left.point near

end MandelbrotArea.Periods.Renorm.Coverage.Surface
