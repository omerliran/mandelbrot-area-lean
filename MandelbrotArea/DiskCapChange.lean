module

public import MandelbrotArea.DiskCapBasic

/-!
# Keeping the same capped path when marks are removed
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M K U V Y : Set ℂ} {a b : ℂ} {γ η ρ : C(I,ℂ)}

public theorem OpenCap.change (d : OpenCap M U a ρ) (v : K ⊆ M) (w : U ⊆ Y) :
    OpenCap K Y a ρ :=
  ⟨d.start, fun t => w (d.inside t), fun t p m => d.miss t p (v m)⟩

public theorem CapJoin.change {W : Set ℂ} (d : CapJoin M U V a b γ η ρ)
    (v : K ⊆ M) (u : U ⊆ Y) (w : V ⊆ W) : CapJoin K Y W a b γ η ρ :=
  ⟨d.first.change v u, d.last.change v w, d.start, d.finish, fun t m => d.miss t (v m)⟩

public theorem CapJoin.same_path {W : Set ℂ} (d : CapJoin M U V a b γ η ρ)
    (g : CapJoin K Y W a b γ η ρ) : d.path = g.path := rfl

end MandelbrotArea.Periods.Renorm.Coverage.Surface
