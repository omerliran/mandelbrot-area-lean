module

public import MandelbrotArea.FollowTipBasic

/-!
# Following an unmarked tip track preserves the cap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U : Set ℂ} {a : ℂ} {γ η : C(I,ℂ)}

public theorem OpenCap.follow (h : OpenCap M U a γ) (e : γ 1 = η 0)
    (u : ∀ t, η t ∈ U) (m : ∀ t, η t ∉ M) (s : I) :
    OpenCap M U a (followTip γ η e s) := by
  have p := e.trans (pathPart_zero η 0 s).symm
  refine ⟨(splice_zero p).trans h.start,
    splice_inside p h.inside (fun t => u (timePart 0 s t)),?_⟩
  intro t w
  rcases eq_or_ne t 1 with rfl | v
  · rw [followTip_one]
    exact m s
  exact splice_avoids (fun r q _ => h.miss r q) (fun r _ _ => m (timePart 0 s r))
    p (h.miss 1 one_ne_zero) t w v

end MandelbrotArea.Periods.Renorm.Coverage.Surface
