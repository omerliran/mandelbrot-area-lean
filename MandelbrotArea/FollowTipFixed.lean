module

public import MandelbrotArea.FollowTipBasic

/-!
# Comparing caps at fixed tips in neighborhoods with several marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {a b a' b' : ℂ} {γ η ρ α ξ β : C(I,ℂ)}

public theorem CapJoin.tips (h : CapJoin M U V a b γ η ρ)
    (k : CapJoin M U V a' b' α ξ β) (u : OnlyTips M U) (v : OnlyTips M V)
    (i : a ∈ M) (l : b ∈ M) (i' : a' ∈ M) (l' : b' ∈ M) (e : η = ξ) :
    Same M h.path k.path := by
  subst ξ
  have first := u i i' h.first k.first (h.start.trans k.start.symm)
  have last := v l l' h.last k.last (h.finish.trans k.finish.symm)
  have mid : Same M η η := JoinedIn.refl ⟨rfl,rfl,fun t _ _ => h.miss t⟩
  have left := first.splice mid h.start k.start (h.first.miss 1 one_ne_zero)
  refine left.splice (backPath_same last) h.meet k.meet ?_
  rw [splice_one]
  exact h.miss 1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
