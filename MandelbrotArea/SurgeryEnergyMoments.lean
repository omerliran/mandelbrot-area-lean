module

public import MandelbrotArea.SurgeryEnergyKernel
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# All angular moments give simultaneous savings in the energy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Energy

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}


variable {ι : Type*} {F : Finset ι} {X : ι → ℂ} {W : ι → ℝ}

public theorem expansion_sum (W : ι → ℝ) (p : 0 ≤ α) (q : α < 1)
    (h : ∀ i ∈ F, ‖X i‖ ≤ 1) :
    HasSum (fun m : ℕ ↦ α^m / m * ‖moment F W X m‖^2) (totalKernel F W X α) := by
  have k : HasSum (fun m : ℕ ↦ ∑ i ∈ F, ∑ j ∈ F,
      W i * W j * (((α:ℂ)*X i*conj (X j))^m / m).re) (totalKernel F W X α) := by
    rw [totalKernel]
    apply hasSum_sum
    intro i a
    apply hasSum_sum
    intro j b
    exact (expansion p q (h i a) (h j b)).mul_left (W i * W j)
  exact k.congr_fun (fun m ↦ (factor F W X m α).symm)

public theorem moments (W : ι → ℝ) (p : 0 ≤ α) (q : α < 1)
    (h : ∀ i ∈ F, ‖X i‖ ≤ 1) (S : Finset ℕ) :
    ∑ m ∈ S, α^m / m * ‖moment F W X m‖^2 ≤ totalKernel F W X α := by
  have y := expansion_sum W p q h
  exact (y.summable.sum_le_tsum S (fun _ _ ↦ by positivity)).trans_eq y.tsum_eq

public theorem single (W : ι → ℝ) (p : 0 ≤ α) (q : α < 1)
    (h : ∀ i ∈ F, ‖X i‖ ≤ 1) (m : ℕ) :
    α^m / m * ‖moment F W X m‖^2 ≤ totalKernel F W X α := by
  simpa using moments W p q h {m}

end Energy

end
end MandelbrotArea.Periods.Surgery
