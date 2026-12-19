module

public import MandelbrotArea.SurgeryTerminalPackingCoverage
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
# Spatial growth of inverse derivative sums suffices for coverage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MassClock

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

public theorem fixed (k : 1 ≤ K) (b : 0 < B) (v : 0 ≤ ξ) :
    ∃ L D : ℝ, 6000 ≤ L ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ K → Contacts.Deep c n L → Bound c n B ξ →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨m,l⟩ := exists_nat_gt ξ
  have g := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sub_pos.mpr l)))
  obtain ⟨L,D,t,p,F⟩ := High.exact_period k (div_pos (by positivity : 0 < 2*B*Real.exp ξ) g) m
  exact ⟨L,D,t,p,fun s j e h u ↦ F s j e h
    (u.high s (Powers.weaker h (by linarith only [t])) b v l)⟩

public theorem coverage (k : 1 ≤ K) (v : 0 ≤ ξ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ Bound c n B ξ) → Ample c := by
  obtain ⟨L,D,l,d,F⟩ := fixed k one_pos v
  refine ⟨1/(2*Real.exp (ξ*Real.log L)),by positivity,?_⟩
  intro c s h
  apply VariableDisk.repeated d
  apply (h.and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨⟨e,g⟩,z⟩
  obtain ⟨y,t⟩ := g.small s (by linarith only [l]) v
  exact F s z e y t

end MassClock

end
end MandelbrotArea.Periods.Surgery
