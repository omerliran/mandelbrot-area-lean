module

public import MandelbrotArea.RescaleBranchRadius
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# An entire quotient for two integer multiples of a return period
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Circuit
open Span.Branch Powers
variable {C L : ℝ} {S : Set ℂ}

/-- The iterate based at zero equals its critical value plus an
entire multiple of the square of its starting point. -/
public lemma square (a : Differentiable ℂ f) (i : ℕ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z, (quad z)^[i+1] (f z) = critical i z + f z^2 * g z := by
  induction i with
  | zero =>
    refine ⟨fun _ ↦ 1,differentiable_const _,fun z ↦ ?_⟩
    simp [critical,quad,add_comm]
  | succ i ih =>
    obtain ⟨g,b,e⟩ := ih
    refine ⟨fun z ↦ g z * (2*critical i z + f z^2*g z),
      b.mul (((differentiable_const _).mul (critical_entire i)).add ((a.pow 2).mul b)),
      fun z ↦ ?_⟩
    rw [iterate_succ_apply',e,critical,quad]
    ring

public theorem quotient (i m : ℕ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ z, (quad z)^[(i+1)*m] 0 = critical i z * g z) ∧
    (∀ z, critical i z = 0 → 0 < m → g z = 1) := by
  induction m with
  | zero =>
    exact ⟨fun _ ↦ 0,differentiable_const _,fun z ↦ by simp,fun _ _ l ↦ (lt_irrefl _ l).elim⟩
  | succ m ih =>
    obtain ⟨g,b,v,_⟩ := ih
    obtain ⟨h,a,w⟩ := square ((critical_entire i).mul b) i
    refine ⟨fun z ↦ 1+critical i z * g z^2 * h z,
      (differentiable_const _).add (((critical_entire _).mul (b.pow _)).mul a),
      fun z ↦ ?_,fun z e _ ↦ by simp [e]⟩
    rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,v]
    have t : (quad z)^[i+1] (critical i z*g z) =
        critical i z+(critical i z*g z)^2*h z := w z
    rw [t]
    ring

public lemma remainder (p : critical i a = 0) (n : ℕ) :
    (quad a)^[n%(i+1)] 0 = (quad a)^[n] 0 := by
  obtain ⟨_,_,e,_⟩ := quotient i (n/(i+1))
  have v := e a
  rw [p,zero_mul] at v
  exact (congrArg ((quad a)^[n%(i+1)]) v).symm.trans
    ((iterate_add_apply _ _ _ _).symm.trans
      (congrArg (fun j ↦ (quad a)^[j] 0) (Nat.mod_add_div _ _)))

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
