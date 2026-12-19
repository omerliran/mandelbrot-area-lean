module

public import MandelbrotArea.RimReturnExteriorNice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# A nice neighborhood with an extended inverse for each exterior return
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

/-- The inverse on the large disk maps the 256-fold disk back inside the
nice neighborhood and stays uniformly away from zero there. -/
public structure Couple (c : ℂ) (r ε : ℝ) (U : Set ℂ) : Prop where
  nice : Nice c r U
  edge : U ⊆ ball 0 ((1+ε)*r)
  branches : ∀ {y : ℂ} {k : ℕ}, 0 < k → y ∈ U → r/2 ≤ ‖y‖ → (quad c)^[k] y ∈ U →
    (∀ j, 0 < j → j < k → (quad c)^[j] y ∉ U) →
    ∃ ψ, CentralInverse c k (1024*r) ψ ∧ ψ ((quad c)^[k] y) = y ∧
      MapsTo ψ (ball 0 (256*r)) (U \ closedBall 0 (r/4)) ∧
      ∀ j, 0 < j → j < k → Disjoint ((quad c)^[j] '' (ψ '' U)) U

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
