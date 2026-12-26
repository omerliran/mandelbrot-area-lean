module

public import MandelbrotArea.SweepFrameBasic

/-!
# Transporting a sweep and its traces by an injective map
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Λ : Type} {M : Set ℂ}
variable (W : Sweep Λ M)

@[expose] public def Sweep.push (J : ℂ → ℂ) (i : Injective J)
    (c : ∀ l, Continuous (J ∘ W.atPt l)) : Sweep Λ (J '' M) where
  atPt l := J ∘ W.atPt l
  cont := c
  start l u := mem_image_of_mem J (W.start l u)
  finish l u := mem_image_of_mem J (W.finish l u)
  away l u t h := by
    rintro ⟨z,a,e⟩
    exact W.away l u t h (i e ▸ a)
  joint l k u v t r h q e := W.joint l k u v t r h q (i e)

public theorem Sweep.push_trace (J : ℂ → ℂ) (i : Injective J)
    (c : ∀ l, Continuous (J ∘ W.atPt l)) (b : I) :
    (W.push J i c).trace b = J '' W.trace b := by
  rw [Sweep.trace, Sweep.trace, image_union, image_iUnion]
  exact congrArg (fun A => J '' M ∪ A)
    (iUnion_congr fun l => range_comp J (fun t : I => W.atPt l (b,t)))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
