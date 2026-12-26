module

public import MandelbrotArea.RootStepBasic
import MandelbrotArea.WindowTransferLiftPaths

/-!
# Uniqueness of endpoint transport away from the puncture
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a x y z : ℂ} {γ : C(I,ℂ)}

public theorem RootStep.unique (h : RootStep a γ x y) (g : RootStep a γ x z)
    (m : ∀ t, γ t ≠ a) : y = z := by
  obtain ⟨ρ, rfl, rfl, p⟩ := h
  obtain ⟨η, start, rfl, q⟩ := g
  have nz (t : I) : η t ≠ 0 := by
    intro e
    exact sub_ne_zero.mpr (m t) (by rw [← q t, e, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  have sq (t : I) : (ρ t / η t) ^ 2 = 1 := by
    rw [div_pow, p, q, div_self (sub_ne_zero.mpr (m t))]
  have ne (t : I) : ρ t / η t ≠ 0 := by
    intro e
    simpa [e] using sq t
  have eq := Carry.square_constant (f := fun t => ρ t / η t)
    (ρ.continuous.div η.continuous nz) ne (fun s t => (sq s).trans (sq t).symm) 1 0
  rw [← start, div_self (nz 0)] at eq
  exact (div_eq_one_iff_eq (nz 1)).mp eq

end MandelbrotArea.Periods.Renorm.Coverage.Surface
