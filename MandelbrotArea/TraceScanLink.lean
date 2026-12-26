module

public import MandelbrotArea.TraceScanBasic

/-!
# Linked path lists, allowed letters and prefixes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a₀ : ℂ} {p : ℂ → C(I,ℂ) → Prop} {w : List C(I,ℂ)}

public theorem LinkedFrom.first (u : LinkedFrom a₀ w) (v : w ≠ []) :
    a₀ ∈ sourcesOf w := by
  cases w with
  | nil => exact (v rfl).elim
  | cons τ w =>
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨τ,List.mem_cons_self,u.1⟩)

public theorem LinkedFrom.build (u : LinkedFrom a₀ w)
    (v : ∀ τ ∈ w, p (τ 0) τ) : Follows p a₀ w := by
  induction w generalizing a₀ with
  | nil => exact True.intro
  | cons τ w ih =>
    have t := v τ List.mem_cons_self
    rw [u.1] at t
    exact ⟨t,ih u.2 (fun ξ h => v ξ (List.mem_cons_of_mem τ h))⟩

public theorem LinkedFrom.take (u : LinkedFrom a₀ w) (n : ℕ) :
    LinkedFrom a₀ (w.take n) := by
  induction w generalizing a₀ n with
  | nil => rwa [List.take_nil]
  | cons τ w ih =>
    cases n with
    | zero => exact True.intro
    | succ n => exact ⟨u.1,ih u.2 n⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
