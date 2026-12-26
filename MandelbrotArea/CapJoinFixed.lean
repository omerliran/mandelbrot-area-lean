module

public import MandelbrotArea.CapJoinBasic

/-!
# Changing the two caps while fixing the common middle path
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {x y : ℂ} {f g : ℂ → ℂ}
  {γ η ρ α β : C(I,ℂ)}

public theorem CapJoin.fixed (h : CapJoin M U V x y γ η ρ) (k : CapJoin M U V x y α η β)
    (d : CapChart M U x f) (e : CapChart M V y g) :
    Same M h.path k.path := by
  have a := h.first.same k.first d (h.start.trans k.start.symm)
  have b := backPath_same (h.last.same k.last e (h.finish.trans k.finish.symm))
  have m : Same M η η := JoinedIn.refl ⟨rfl, rfl, fun t _ _ => h.miss t⟩
  have l : γ 1 ∉ M := by rw [h.start]; exact h.miss 0
  refine (a.splice m h.start k.start l).splice b h.meet k.meet ?_
  rw [splice_one]
  exact h.miss 1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
