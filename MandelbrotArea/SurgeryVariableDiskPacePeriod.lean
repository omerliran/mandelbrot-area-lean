module

public import MandelbrotArea.SurgeryVariableDiskPaceCubic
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
# An exact-period component at a single deep return meeting time-power conditions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace VariableDisk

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

public theorem paced_period (k : 1 ≤ K) (a : 0 < A) (b : 0 < B)
    (v : 0 ≤ ξ) (w : 0 ≤ ω) (y : ξ+ω < 2) :
    ∃ L D : ℝ, 6000 ≤ L ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ K → Contacts.Deep c n L → Pace c n B ξ → Slope c n A ω →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨C,p,F⟩ := paced_reserve a b v w y
  obtain ⟨L,D,l,d,h⟩ := Lift.exact_period k p
    (show 0 < (2-(ξ+ω))/8 by linarith only [y]) (by linarith only [v,w])
  rw [show 4*((2-(ξ+ω))/8) = (2-(ξ+ω))/2 by ring] at h
  refine ⟨L,D,l,d,?_⟩
  intro c n s m u g r z
  exact h s m u g (F s (Powers.weaker g (by linarith only [l])) r z)

/-- No condition on earlier derivatives. -/
public theorem fast_period (k : 1 ≤ K) (b : 0 < B) (v : 0 ≤ ξ) (w : ξ < 1/2) :
    ∃ L D : ℝ, 6000 ≤ L ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ K → Contacts.Deep c n L → Pace c n B ξ →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨L,D,l,d,h⟩ := paced_period k (show 0 < 4096*(B*Real.exp (4*ξ))^3 by positivity)
    b v (show 0 ≤ 3*ξ by positivity) (by linarith only [w])
  exact ⟨L,D,l,d,fun s m u g r ↦ h s m u g r (r.cubic s b v)⟩

/-- At a low record every exponent below two is allowed. -/
public theorem low_period (k : 1 ≤ K) (b : 0 < B) (v : 0 ≤ ξ) (w : ξ < 2) :
    ∃ L D : ℝ, 6000 ≤ L ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      Low c K (n+1) → Contacts.Deep c n L → Pace c n B ξ →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨L,D,l,d,h⟩ := paced_period k (show 0 < 512*K by positivity) b v le_rfl
    (by linarith only [w] : ξ+0 < 2)
  refine ⟨L,D,l,d,?_⟩
  intro c n s m u g r
  refine h s m u.bounded g r ?_
  intro i f
  rw [zero_mul,Real.exp_zero,mul_one]
  have a := low_floor s k u (Powers.weaker g (by linarith only [l])) (i+1)
    (Nat.succ_le_succ f.le)
  rw [← one_div,div_le_iff₀ (norm_pos_iff.mpr (no_short_of_out s (i+1)).nonzero),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp a

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
