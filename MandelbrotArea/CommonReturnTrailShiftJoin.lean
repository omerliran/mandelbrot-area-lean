module

public import MandelbrotArea.CommonReturnTrails
public import MandelbrotArea.CommonReturnTrailShift
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Compact

/-!
# Persistence of endpoint-preserving homotopy away from moving punctures
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x : ℂ} {γ η : C(I,ℂ)} {a' c' : ℂ → ℂ} {p : ℕ → ℂ → ℂ}

/-- Shift every path in a fixed homotopy by the same endpoint adjustment.
Compactness of the two time intervals keeps the shifted homotopy away
from all the moving punctures for parameters sufficiently near `x`. -/
public theorem shift_join (d : Continuous a') (e : Continuous c') (k : ∀ i < m, Continuous (p i))
    (h : JoinedIn (trails (a' x) (c' x) (avoid m p x)) γ η) :
    ∀ᶠ y in 𝓝 x, JoinedIn (trails (a' y) (c' y) (avoid m p y))
      (shiftPath a' c' x y γ) (shiftPath a' c' x y η) := by
  obtain ⟨α,ha⟩ := h
  have j : Continuous (fun v : ℂ × I × I ↦ shiftPath a' c' x v.1 (α v.2.1) v.2.2) :=
    ((shift_continuous d e x).comp (continuous_fst.prodMk
      (α.continuous.comp continuous_snd.fst))).eval continuous_snd.snd
  have safe : ∀ᶠ y in 𝓝 x, ∀ w ∈ (univ : Set (I × I)),
      shiftPath a' c' x y (α w.1) w.2 ∈ avoid m p y := by
    refine isCompact_univ.eventually_forall_of_forall_eventually ?_
    intro w _
    refine (eventually_all_finite (finite_Iio m)).mpr ?_
    intro i hi
    apply (isOpen_ne_fun j ((k i hi).comp continuous_fst)).eventually_mem
    change shiftPath a' c' x x (α w.1) w.2 ≠ p i x
    rw [shift_self]
    exact (ha w.1).2.2 w.2 i hi
  filter_upwards [safe] with y hy
  have r : Continuous (shiftPath a' c' x y) :=
    (shift_continuous d e x).comp (continuous_const.prodMk continuous_id')
  refine ⟨α.map r,fun t ↦ ?_⟩
  have s := shift_ends (ha t).1 (ha t).2.1 y
  exact ⟨s.1,s.2,fun w ↦ hy (t,w) (mem_univ _)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
