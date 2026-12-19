module

public import MandelbrotArea.SurgeryTerminalPackingEnergy
public import MandelbrotArea.QuadHighCoverage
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
# Coverage from isolated derivative records, with no prior timing hypothesis
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace TerminalPacking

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

public theorem exact_period (k : 1 ≤ K) (a : 1 ≤ A) (w : 0 ≤ ω) :
    ∃ L D : ℝ, 6000 ≤ L ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ K → Contacts.Deep c n L → Slope c n A ω →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨m,l⟩ := exists_nat_gt (4+3*ω)
  obtain ⟨B,b,G⟩ := energy k a w l
  obtain ⟨L,D,t,p,F⟩ := High.exact_period k b m
  exact ⟨L,D,t,p,fun s j e h u ↦ F s j e h
    (G s (Powers.weaker h (by linarith only [t])) e u)⟩

public theorem coverage (s : c ∉ attracting) (k : 1 ≤ K) (a : 1 ≤ A) (w : 0 ≤ ω)
    (h : ∀ L : ℝ, 6000 ≤ L → ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧
      Contacts.Deep c n L ∧ Slope c n A ω) : Ample c := by
  obtain ⟨L,D,l,d,F⟩ := exact_period k a w
  apply VariableDisk.repeated d
  exact ((h L l).and_eventually (eventually_gt_atTop 0)).mono
    fun _ g ↦ F s g.2 g.1.1 g.1.2.1 g.1.2.2

public theorem low_period (k : 1 ≤ K) :
    ∃ L D : ℝ, 6000 ≤ L ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      Low c K (n+1) → Contacts.Deep c n L →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨B,b,G⟩ := low k
  obtain ⟨L,D,t,p,F⟩ := High.exact_period k b 5
  exact ⟨L,D,t,p,fun s j e h ↦ F s j e.bounded h
    (G s (Powers.weaker h (by linarith only [t])) e)⟩

public theorem low_coverage (s : c ∉ attracting) (k : 1 ≤ K)
    (h : ∀ L : ℝ, 6000 ≤ L → ∃ᶠ n in atTop,
      Low c K (n+1) ∧ Contacts.Deep c n L) : Ample c := by
  obtain ⟨L,D,l,d,F⟩ := TerminalPacking.low_period k
  apply VariableDisk.repeated d
  exact ((h L l).and_eventually (eventually_gt_atTop 0)).mono fun _ g ↦ F s g.2 g.1.1 g.1.2

end TerminalPacking

end
end MandelbrotArea.Periods.Surgery
