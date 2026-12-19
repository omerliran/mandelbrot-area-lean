module

public import MandelbrotArea.SurgeryFlightPressureApprox
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Ray.Koebe.Koebe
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
# A finite polynomial test away from the postcritical orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
variable {R₀ : ι → ℝ} {J : ℕ}
variable {B₀ : ι → Fin (N+1) → ℂ}

public theorem finite (s : InfiniteReturns c) (h : ¬Ample c) (b : 1 ≤ B) (N : ℕ) :
    ∃ R r : ℝ, 1 ≤ R ∧ 0 < r ∧ ∀ {k : ℕ} {F : ℂ → ℂ} {b₀ : Fin (N+1) → ℂ},
    ‖critical k c‖ < r → Shielded c k B → Budget c 0 F (1/R) →
    (∀ j, ‖b₀ j‖ ≤ 1) → 1 ≤ ∑ j, ‖b₀ j‖ →
    ∃ z, TestedOn c k R z ∧ 1/R < ‖zoom (critical k c) F z - poly b₀ z‖ := by
  let L := Ultrafilter.of (atTop:Filter ℝ)
  obtain ⟨r,p,H⟩ := exclude L s h b N
  by_contra! V
  let D := fun x : ℝ ↦ max x 1
  have d : Tendsto D (L:Filter ℝ) atTop :=
    (tendsto_atTop_mono (f:=id) (fun x ↦ le_max_left x 1) tendsto_id).mono_left
      (Ultrafilter.of_le _)
  choose k F b₀ q Y Z f g m using fun x ↦ V (D x) r (le_max_right _ _) p
  have T : Tested c k (L:Filter ℝ) F B :=
    ⟨Y,fun x ↦ 1/D x,tendsto_const_nhds.div_atTop d,Z⟩
  obtain ⟨b₁,e,W⟩ := extract L f g
  obtain ⟨U,t,t₀,o,u,Q⟩ := clear_domain s b L Y
  apply e
  apply H q T t₀ o u
  intro x y
  obtain ⟨i,j⟩ := Q x y
  exact approximate i j d W m

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
