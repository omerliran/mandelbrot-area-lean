module

public import MandelbrotArea.PairGeometryBasic

/-!
# Distinct physical endpoints of the primary gap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b : ℂ} {P : ℂ ≃ₜ ℂ} {K : Set ℂ} {m h : ℕ} {a₀ : ℝ}
  {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {X : Set C(I,ℂ)} {ω : List C(I,ℂ)}
  {L : ℝ → ℂ} {F : Set (ℝ → ℂ)} {d : DiskFrames (markSet m x P h) D χ}

public theorem PrimaryLeaf.distinct (v : PrimaryLeaf d L) (r : CodeLeaf d a b ω L)
    (fam : CrossingFamily m x P K a₀ X)
    (q : L ∈ F) (sub : projectedGaps d F 0 ⊆ X) :
    a ≠ b := by
  obtain ⟨p, cL, y, z, g, active⟩ := v
  obtain ⟨_, _, word, _⟩ := r
  have left := (g.left.promote p).unique d.layer word.ends.1
  have right := (g.right.promote p).unique d.layer word.ends.2.1
  have ne := fam.distinct _ (sub (g.projected q active))
  rwa [iterate_zero_apply, g.path_zero, g.path_one, left, right] at ne

end MandelbrotArea.Periods.Renorm.Coverage.Surface
