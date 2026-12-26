module

public import MandelbrotArea.CapJoinBasic

/-!
# Endpoints and open part of a capped path

Both seams are unmarked since they are the ends of the middle path.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {x y : ℂ} {γ η ρ : C(I,ℂ)}

public theorem CapJoin.zero (h : CapJoin M U V x y γ η ρ) : h.path 0 = x :=
  (splice_zero h.meet).trans ((splice_zero h.start).trans h.first.start)

public theorem CapJoin.one (h : CapJoin M U V x y γ η ρ) : h.path 1 = y :=
  (splice_one h.meet).trans ((backPath_one ρ).trans h.last.start)

public theorem CapJoin.avoids (h : CapJoin M U V x y γ η ρ) :
    ∀ t, t ≠ 0 → t ≠ 1 → h.path t ∉ M := by
  refine splice_avoids ?_ (fun t _ p => h.last.rev_miss t p) h.meet ?_
  · exact splice_avoids (fun t p _ => h.first.miss t p) (fun t _ _ => h.miss t)
      h.start (by rw [h.start]; exact h.miss 0)
  · rw [splice_one h.start]
    exact h.miss 1

public theorem CapJoin.horizontal (h : CapJoin M U V x y γ η ρ) (a : x ∈ M) (b : y ∈ M) :
    Horizontal M h.path :=
  ⟨h.zero.symm ▸ a,h.one.symm ▸ b,rfl,rfl,h.avoids⟩

public theorem CapJoin.eq_path {P Q : Set ℂ} (h : CapJoin M U V x y γ η ρ)
    (k : CapJoin M P Q x y γ η ρ) : h.path = k.path := rfl

end MandelbrotArea.Periods.Renorm.Coverage.Surface
