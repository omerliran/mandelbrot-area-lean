module

public import MandelbrotArea.FollowTipBasic

/-!
# Joint continuity of the extended caps and their marked homotopy
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {a b : ℂ} {γ η : C(I,ℂ)}

public theorem followTip_cont (e : γ 1 = η 0) :
    Continuous (fun q : I × I => followTip γ η e q.1 q.2) := by
  have t : Continuous (fun q : I × I => timePart 0 q.1 q.2) :=
    Continuous.subtype_mk (continuous_const.lineMap
      (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)) _
  exact splice_family (A := fun _ => γ) (B := fun u => pathPart η 0 u)
    (γ.continuous.comp continuous_snd) (η.continuous.comp t)
    (fun u => e.trans (pathPart_zero η 0 u).symm)

/-- Moving the three pieces together preserves the marked path class. -/
public theorem CapJoin.family {A B C : I → C(I,ℂ)}
    (h : ∀ u, CapJoin M U V a b (A u) (B u) (C u))
    (p : Continuous (fun q : I × I => A q.1 q.2))
    (q : Continuous (fun q : I × I => B q.1 q.2))
    (r : Continuous (fun q : I × I => C q.1 q.2)) :
    Same M (h 0).path (h 1).path :=
  same_square (fun z => (h z.1).path z.2) (CapJoin.travel h p q r)
    (fun _ => rfl) (fun _ => rfl)
    (fun u => (h u).zero.trans (h 0).zero.symm)
    (fun u => (h u).one.trans (h 0).one.symm)
    (fun z => (h z.1).avoids z.2)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
