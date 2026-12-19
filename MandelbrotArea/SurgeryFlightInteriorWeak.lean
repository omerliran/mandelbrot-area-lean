module

public import MandelbrotArea.SurgeryFlightInteriorEarly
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
# A uniformly isolated early marker forced by every sufficiently weak visit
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

public theorem marker (b : 1 ≤ B) (t : 1 ≤ T) (a : 1 ≤ A) :
    ∃ γ ε S : ℝ, ∃ M : ℕ, 0 < γ ∧ 0 < ε ∧ 1 ≤ S ∧ 2 ≤ M ∧
      ∀ u : ℕ, ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k i : ℕ} {r R δ : ℝ},
      Source c k r R A B δ → i ≤ k → ‖critical i c‖ ≤ T*r → ‖dyn c (i+1)‖ ≤ θ →
      ∃ j < i, (u+M)*(j+1) ≤ i+1 ∧ ε ≤ ‖dyn c (j+1)‖ ∧ ‖critical j c‖ ≤ S*r ∧
        ∀ l, M*(l+1) ≤ k+1 → l ≠ j →
          γ*r^2 ≤ dist (critical (l+1) c) (critical (j+1) c) := by
  obtain ⟨α,κ,_,p,v,q,w,_,H⟩ := NearlyNeutral.shielded b t
  let S := MandelbrotArea.Univalent.stretch (1-κ)
  have f : 1 ≤ S := Gap.stretch_one q w
  have d : 0 < κ^3/256 := by positivity
  obtain ⟨γ,M,e,h,U⟩ := band b f a d
  refine ⟨γ,_,S,M,e,d,f,h,?_⟩
  intro u
  obtain ⟨θ,y,F⟩ := H (u+M) 1 one_pos
  refine ⟨θ,y,?_⟩
  intro c k i r R δ Ω l g j
  obtain ⟨m,z,g₁,g₂,_⟩ := F Ω.returns Ω.shield l (by rw [Ω.final]; exact g) j
  obtain ⟨o,_,x,_,V⟩ := NearlyNeutral.bounds z
  rw [Ω.final] at V
  have W : ‖critical (m-1) c‖ ≤ S*r :=
    V.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left Ω.pos.le v)
      (zero_le_one.trans f))
  have J : M*m ≤ k+1 :=
    ((Nat.mul_le_mul_right m (Nat.le_add_left M u)).trans g₂).trans (Nat.succ_le_succ l)
  refine ⟨m-1,by omega,by rwa [Nat.sub_add_cancel o],?_,W,?_⟩
  · rw [Nat.sub_add_cancel o]; linarith only [x]
  exact U Ω (by rwa [Nat.sub_add_cancel o]) (by rw [Nat.sub_add_cancel o];linarith only [x]) W

end FlightInterior

end
end MandelbrotArea.Periods.Surgery
