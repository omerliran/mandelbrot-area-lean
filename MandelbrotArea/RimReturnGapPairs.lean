module

public import MandelbrotArea.RimReturnGapSupply
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A single remaining simultaneous obstruction to the coverage inequality
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

/-- Both parameter-space obstructions must occur even with absolute
bounds on the derivative and the comparability of the orbit. -/
public theorem uniform_pairs :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧
      ∀ c : ℂ, InfiniteReturns c → ¬Ample c →
      ∀ (N : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ →
      ∃ n z, 0 < n ∧ ‖z‖ < δ ∧ Slow c z n A B ∧ Both c z n N ε := by
  obtain ⟨A,B,p,q,h⟩ := uniform
  refine ⟨A,B,p,q,?_⟩
  intro c s u N ε δ t v
  obtain ⟨r,a,g⟩ := for_preimages s u p q N t
  obtain ⟨n,k,z,b,e⟩ := h c s (min δ r) (lt_min v a)
  obtain ⟨d,l⟩ := lt_min_iff.mp b
  exact ⟨n,z,k,d,e,g k l e⟩

public theorem pairs (s : InfiniteReturns c) (h : ¬Ample c) : PersistentPairs c :=
  (failure_cases s h).resolve_right (not_missing s)

public theorem coverage_of_no_pairs (s : InfiniteReturns c) (h : ¬PersistentPairs c) :
    Ample c :=
  by_contra fun v ↦ h (pairs s v)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
