module

public import MandelbrotArea.SewPieceBasic

/-!
# Closed gap avoidance and the exact capped path
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {e : K ⊆ M}

public theorem DiskGap.closed_miss (g : DiskGap M D L α β a b) (d : DiskLayer M D)
    (cL : ContinuousOn L (Icc 0 1)) : ∀ s ∈ Icc α β, L s ∉ M := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | left
  · exact d.rim_unmarked g.left.mark (g.ends d cL).1
  rcases eq_or_lt_of_le hs.2 with rfl | right
  · exact d.rim_unmarked g.right.mark (g.ends d cL).2
  exact fun hit => g.clear s ⟨left, right⟩ _ hit (interior_subset (d.pointed _ hit).interior)

private theorem CapJoin.path_congr {U V : Set ℂ} {γ η ρ γ' η' ρ' : C(I,ℂ)}
    (d : CapJoin K U V a b γ η ρ) (g : CapJoin M U V a b γ' η' ρ')
    (left : γ = γ') (middle : η = η') (right : ρ = ρ') : d.path = g.path := by
  subst γ' η' ρ'
  exact d.same_path g

public theorem CutPiece.at_gap {U₁ : Set ℂ} (d : CutPiece K M D L α β a b)
    (g : DiskGap U₁ D L α β a b) (w : U₁ ⊆ N) :
    d.path cL f p e = g.path cL f w :=
  (d.caps cL f p e).path_congr (g.join cL f w)
    (congrArg (f.cap a) (g.arc_zero cL).symm) rfl (congrArg (f.cap b) (g.arc_one cL).symm)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
