module

public import MandelbrotArea.SurgeryFlightInteriorSpacing
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# An isolated postcritical value at every sufficiently early strong visit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FlightInterior

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open Cascade
open Gap.RigidReturn.Sweep
open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix
open VariableDisk
open Gap.ContactsAtScale
open TerminalPacking
open QuadTransfer.Bands.Test.Flight
variable {a₀ b₁ β₀ d₀ : ℝ}
open FlightWindow
variable {u : ℕ}

/-- A sufficiently early visit has a uniform disk free from all earlier
postcritical values, including the values with arbitrarily small derivative. -/
public theorem early (b : 1 ≤ B) (t : 1 ≤ T) (a : 1 ≤ A) (e : 0 < ε) :
    ∃ γ : ℝ, ∃ M : ℕ, 0 < γ ∧ 2 ≤ M ∧
      ∀ {c : ℂ} {k j : ℕ} {r R δ : ℝ},
        Source c k r R A B δ → M*(j+1) ≤ k+1 →
        ε ≤ ‖dyn c (j+1)‖ → ‖critical j c‖ ≤ T*r →
        ∀ i < j, γ*r^2 ≤ dist (critical (i+1) c) (critical (j+1) c) := by
  obtain ⟨γ,N,p,H⟩ := spacing b t a e 1
  refine ⟨γ,N+2,p,by omega,?_⟩
  intro c k j r R δ Ω l g h i m
  rw [Nat.add_mul,Nat.mul_succ] at l
  have U : Interior k (j+1) 1 := Interior.of_mul (by omega)
  by_contra! v
  have W := H Ω m (by omega) U g h v
  have T := Nat.mul_le_mul_left N (Nat.sub_le j i)
  omega

public theorem band (b : 1 ≤ B) (t : 1 ≤ T) (a : 1 ≤ A) (e : 0 < ε) :
    ∃ γ : ℝ, ∃ M : ℕ, 0 < γ ∧ 2 ≤ M ∧
      ∀ {c : ℂ} {k j : ℕ} {r R δ : ℝ},
        Source c k r R A B δ → M*(j+1) ≤ k+1 →
        ε ≤ ‖dyn c (j+1)‖ → ‖critical j c‖ ≤ T*r →
        ∀ i, M*(i+1) ≤ k+1 → i ≠ j →
          γ*r^2 ≤ dist (critical (i+1) c) (critical (j+1) c) := by
  obtain ⟨α,p,H⟩ := FlightInterior.finite b t a e
  obtain ⟨θ,_,q,F⟩ := H 1
  have t' : 1 ≤ T+1 := by linarith only [t]
  obtain ⟨η,M,v,w,G⟩ := early b t' a (lt_min e q)
  let γ := min α (min η 1)
  refine ⟨γ,M,by unfold γ; positivity,w,?_⟩
  intro c k j r R δ Ω l g h i m n
  have D := (Nat.mul_le_mul_right (j+1) w).trans l
  have U : Interior k (j+1) 1 := Interior.of_mul (by omega)
  by_contra! z
  have L : i ≤ k := by have := (Nat.mul_le_mul_right (i+1) w).trans m; omega
  have J : θ < ‖dyn c (i+1)‖ := by
    have V := F Ω U g h {i} (by
      intro x b
      obtain rfl := Finset.mem_singleton.mp b
      exact ⟨L,z.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg r))⟩)
    exact V.2 i (Finset.mem_singleton_self _)
  have Y : γ ≤ min η 1 := min_le_right _ _
  have Z := z.trans_le (mul_le_mul_of_nonneg_right (Y.trans (min_le_left _ _)) (sq_nonneg r))
  rcases lt_or_gt_of_ne n with n|n
  · exact Z.not_ge (G Ω l ((min_le_left _ _).trans g)
      (by linarith only [h,Ω.pos]) i n)
  have W := FlightInterior.size Ω.pos (Y.trans (min_le_right _ _)) t h z
  rw [dist_comm] at Z
  exact Z.not_ge (G Ω m ((min_le_right _ _).trans J.le) W j n)

end FlightInterior

end
end MandelbrotArea.Periods.Surgery
