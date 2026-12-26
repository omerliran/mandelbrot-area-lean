module

public import MandelbrotArea.SewStageBasic

/-!
# Recovering a matching significant gap from a trimmed span
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b a' b' : ℂ} {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L L' : ℝ → ℂ} {α β α' β' : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {cL' : ContinuousOn L' (Icc 0 1)} {γ : C(I,ℂ)}

public theorem ActiveSpan.partner (g : DiskGap K D L α β a b)
    (i : K ⊆ M) (h : g.essential cL f (i.trans p))
    (d : ActiveSpan f p cL' i α' β' a' b' γ)
    (t : Same K (g.path cL f (i.trans p)) γ) :
    ∃ u : DiskGap K D L' α' β' a b, u.essential cL' f (i.trans p) ∧
      Same K (g.path cL f (i.trans p)) (u.path cL' f (i.trans p)) := by
  have l : a' = a := d.ends.1.symm.trans (t.zero.trans g.path_zero)
  have r : b' = b := d.ends.2.symm.trans (t.one.trans g.path_one)
  subst a' b'
  let u := d.gap g.left.mark g.right.mark
  have s := t.trans (d.at_gap u).symm
  exact ⟨u,Same.not_peripheral s h,s⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
