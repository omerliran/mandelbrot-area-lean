module

public import MandelbrotArea.SurgeryCircuitPhase
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# Factoring the complete circuits in the multiplier coordinate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

public lemma arc (V : ↑components) (v : z ∈ Renorm.disk) (n : ℕ) :
    (1-‖z‖)^2 * ‖dyn (Arc.extended V z) n‖ ≤
      16*‖dyn (Arc.extended V z) (n%period V)‖ := by
  have y := inside (central V) v n
  have j : Periods.index (central V) + 1 = period V := by
    rw [Periods.index,central_spec,Nat.sub_add_cancel (period_pos V)]
  rw [j] at y
  rw [Arc.restrict V v]
  exact y

public lemma divide (V : ↑components) (n : ℕ) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 1) ∧ ∀ z ∈ closedBall (0:ℂ) 1,
      dyn (Arc.extended V z) (n%period V) ≠ 0 ∧
      dyn (Arc.extended V z) n =
        z^(n/period V) * G z * dyn (Arc.extended V z) (n%period V) := by
  obtain ⟨f,a,b⟩ := bounded_unit V n
  obtain ⟨g,d,e⟩ := bounded_unit V (n%period V)
  refine ⟨fun z ↦ f z / g z,fun z m ↦ (a z m).div (d z m) (e z m).1,fun z m ↦ ?_⟩
  have y := (e z m).2.1
  rw [Nat.div_eq_of_lt (Nat.mod_lt _ (period_pos V)),pow_zero,one_mul] at y
  rw [y,(b z m).2.1,mul_assoc,div_mul_cancel₀ _ (e z m).1]
  exact ⟨(e z m).1,rfl⟩

end Circuit

end
end MandelbrotArea.Periods.Surgery
