module

public import MandelbrotArea.DiskGapBasic

/-!
# The capped run on the original open gap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M : Set ℂ} {D : ℂ → Set ℂ} {L : ℝ → ℂ} {α β : ℝ} {a b : ℂ}
  {γ ρ : C(I,ℂ)} {T : ℂ → ℂ}

public theorem DiskGap.capped (g : DiskGap M D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) {J : Type} {S : Layout J} {w v : J}
    (u : CapJoin (T ⁻¹' S.marks) (T ⁻¹' S.island w) (T ⁻¹' S.island v) a b γ (g.arc c) ρ)
    (r : MapsTo (T ∘ g.arc c) (Ioo 0 1) S.region) (e : T a ∈ S.marks) (p : T b ∈ S.marks) :
    CappedRun S T L (Ioo α β) u.path := by
  refine ⟨α, β, g.arc c, γ, ρ, w, v, a, b, u, g.lt.ne, ?_, fun _ => rfl, r, e, p, rfl⟩
  rw [min_eq_left g.lt.le, max_eq_right g.lt.le]

public theorem DiskGap.interval (g : DiskGap M D L α β a b) : Ioo α β ⊆ Ioo (0:ℝ) 1 :=
  Ioo_subset_Ioo g.left.time.1 g.right.time.2

end MandelbrotArea.Periods.Renorm.Coverage.Surface
