module

public import MandelbrotArea.DiskRimBasic

/-!
# Interior images of retained physical disks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a : ℂ} {P : ℂ ≃ₜ ℂ} {m h j i k : ℕ} {ψ φ : ℂ → ℂ} {s : ℝ}
  {G : ℕ → ℂ → ℂ} {D : ℂ → Set ℂ} {T : ℂ → ℂ}

/-- Either iterate sends interior points to interior points of the
island specified by the pushed label. -/
public theorem Layered.mapsTo_inside (l : Layered m x P ψ φ s G k h D)
    (e : T = quad x ∨ T = P ∘ quad x) (p : j ≤ h) (r : i ≤ m)
    (b : (P ∘ quad x)^[j] a = (quad x)^[i] 0) :
    MapsTo (T^[j]) (interior (D a)) (interior (hole m x ψ φ s G k (h-j) i)) := by
  have op : IsOpenMap T := by
    rcases e with rfl | rfl
    · exact iterate_open x 1
    · exact P.isOpenMap.comp (iterate_open x 1)
  have iter (n : ℕ) : IsOpenMap (T^[n]) := by
    induction n with
    | zero => exact iterate_open x 0
    | succ n ih => exact ih.comp op
  intro z u
  exact interior_mono (l.mapsTo_hole e p r b).image_subset
    ((iter j).image_interior_subset _ (mem_image_of_mem _ u))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
