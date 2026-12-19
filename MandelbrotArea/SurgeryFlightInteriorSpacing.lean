module

public import MandelbrotArea.SurgeryFlightInteriorProgression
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
# Separation in time of all close predecessors of an interior strong visit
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

public theorem spacing (b : 1 ≤ B) (t : 1 ≤ T) (a : 1 ≤ A) (e : 0 < ε) (u : ℕ) :
    ∃ γ : ℝ, ∃ N : ℕ, 0 < γ ∧ ∀ {c : ℂ} {k i j : ℕ} {r R δ : ℝ},
      Source c k r R A B δ → i < j → j < k → Interior k (j+1) u →
      ε ≤ ‖dyn c (j+1)‖ → ‖critical j c‖ ≤ T*r →
      dist (critical (i+1) c) (critical (j+1) c) < γ*r^2 →
      k < j+N*(j-i) := by
  obtain ⟨α,p,H⟩ := FlightInterior.finite b t a e
  obtain ⟨θ,N,q,F⟩ := H u
  obtain ⟨γ,y,G⟩ := progression t a q N α p
  refine ⟨min γ α,N,lt_min y p,?_⟩
  intro c k i j r R δ Ω m l U g h z
  have V := F Ω U g h
  have D : θ < ‖dyn c (i+1)‖ := by
    have W := V {i} (by
      intro w f
      obtain rfl := Finset.mem_singleton.mp f
      exact ⟨(m.trans l).le,z.trans_le
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg r))⟩)
    exact W.2 i (Finset.mem_singleton_self _)
  have P := G Ω m.le l D.le h
    (z.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg r)))
  by_contra! L
  let f := fun m : ℕ ↦ j+m*(j-i)
  have I : Injective f := by
    intro m₁ m₂ h
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt m) (Nat.add_left_cancel h)
  have W := (V ((Finset.range (N+1)).image f) (by
    intro z d
    obtain ⟨n,v,rfl⟩ := Finset.mem_image.mp d
    have B : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp v)
    exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_right _ B) _).trans L,P n B⟩)).1
  rw [Finset.card_image_of_injective _ I,Finset.card_range] at W
  exact (Nat.not_succ_le_self _ W)

end FlightInterior

end
end MandelbrotArea.Periods.Surgery
