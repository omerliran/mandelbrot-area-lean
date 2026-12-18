module

public import MandelbrotArea.RimReturnGapTubeIsolate
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# Fixed gains on a shielded subsequence imply coverage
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
namespace PhaseTube
open Rescaling Rescaling.Span Rescaling.Growth RootRing Preimages
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem quiet (s : c ∈ exceptional) (f : ¬Ample c) (b : 1 ≤ B) (p : 0 < δ) :
    ∀ᶠ n in atTop, Shielded c n B → Contacts.gain c n < δ := by
  obtain ⟨K,t,G⟩ := forced_marked p
  obtain ⟨M,v,E⟩ := isolated (travelCost δ) b t
  have a := one_pos.trans_le Span.scale_one
  have u := one_pos.trans_le b
  filter_upwards [G s f (by positivity : 0 < 256*scaleCost*B^2) v] with n H
  intro h
  by_contra! w
  obtain ⟨R,r,D,x,y,z,Q⟩ := H (shielded_slope s.2 b h) w
  exact E s.2 h y z x Q

public theorem coverage (s : c ∈ exceptional) (b : 1 ≤ B) (p : 0 < δ)
    (h : ∃ᶠ n in atTop, Shielded c n B ∧ δ ≤ Contacts.gain c n) : Ample c := by
  by_contra f
  obtain ⟨n,⟨w,d⟩,v⟩ := (h.and_eventually (quiet s f b p)).exists
  exact (v w).not_ge d

end PhaseTube
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
