module

public import MandelbrotArea.TipLiftBasic

/-!
# Lifting a moving middle with a prescribed initial path
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i j : Idx} {r : ℝ}
  {v η ξ : C(I,ℂ)} {F : I × I → ℂ}

public theorem TipSquare.lift (h : TipSquare S.region (S.pool i r) (S.pool j r) η ξ F)
    (a : ∀ t, v t ∈ disk) (e : ∀ t, η t = S.proj (v t)) : ∃ Q, TipLift S F v Q := by
  have start (t : I) : F (0,t) = S.proj (v t) := (h.start t).trans (e t)
  obtain ⟨Q,c,m,w,b⟩ := S.cover.square S.domain h.cont h.inside (a 0) (start 0).symm
  have row : Continuous (fun t : I => Q (0,t)) :=
    c.comp (continuous_const.prodMk continuous_id')
  exact ⟨Q,c,m,w,S.cover.path_unique S.domain row v.continuous (fun t => m (0,t)) a
    (fun t => (w _).trans (start t)) b⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
