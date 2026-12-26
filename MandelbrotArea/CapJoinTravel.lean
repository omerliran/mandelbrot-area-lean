module

public import MandelbrotArea.CapJoinBasic

/-!
# Continuous families of paths capped at both ends
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {x y : ℂ} {f g : ℂ → ℂ}

public theorem CapJoin.travel {A B C : I → C(I,ℂ)}
    (h : ∀ u, CapJoin M U V x y (A u) (B u) (C u))
    (a : Continuous (fun q : I × I => A q.1 q.2))
    (b : Continuous (fun q : I × I => B q.1 q.2))
    (c : Continuous (fun q : I × I => C q.1 q.2)) :
    Continuous (fun q : I × I => (h q.1).path q.2) := by
  have rev : Continuous (fun q : I × I => backPath (C q.1) q.2) :=
    c.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  exact splice_family (A := fun u => splice (A u) (B u) (h u).start)
    (B := fun u => backPath (C u))
    (splice_family a b (fun u => (h u).start)) rev (fun u => (h u).meet)

public theorem CapMiddle.travel {B : I → C(I,ℂ)}
    (h : ∀ u, CapMiddle M U V (B u)) (d : CapChart M U x f) (e : CapChart M V y g)
    (b : Continuous (fun q : I × I => B q.1 q.2)) :
    Continuous (fun q : I × I => ((h q.1).radial d e).path q.2) := by
  refine CapJoin.travel (fun u => (h u).radial d e) ?_ b ?_
  · exact d.ray_cont.comp_continuous (f := fun q : I × I => (B q.1 0,q.2))
      ((b.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
      (fun q => ⟨(h q.1).left,mem_univ _⟩)
  · exact e.ray_cont.comp_continuous (f := fun q : I × I => (B q.1 1,q.2))
      ((b.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
      (fun q => ⟨(h q.1).right,mem_univ _⟩)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
