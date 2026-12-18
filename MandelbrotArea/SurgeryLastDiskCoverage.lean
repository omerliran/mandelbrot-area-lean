module

public import MandelbrotArea.SurgeryLastDiskObstruction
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
# Coverage from any repeated positive gain at bounded spatial derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LastDisk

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

/-- Under failure of coverage, every gain at a bounded derivative is eventually small. -/
public theorem quiet (s : c ∈ exceptional) (f : ¬Ample c) (a : 0 < A) (p : 0 < δ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → Contacts.gain c n < δ := by
  obtain ⟨B,b,H⟩ := impossible
  filter_upwards [PeakTube.forced_large s f p a (by linarith only [b] : 1 ≤ B) b 1] with n G
  intro e
  by_contra! t
  obtain ⟨j,k,ℓ,W⟩ := G e t
  exact H s.2 W.turn

/-- Spatial derivative diverges along every sequence of fixed positive gains
at an exceptional parameter where coverage fails. -/
public theorem divergence (s : c ∈ exceptional) (f : ¬Ample c) (p : 0 < δ) (A : ℝ) :
    ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → A < ‖dyn c (n+1)‖ := by
  filter_upwards [quiet s f (one_pos.trans_le (le_max_left 1 A)) p] with n G
  intro e
  exact lt_of_not_ge fun t ↦ e.not_gt (G (t.trans (le_max_right _ _)))

/-- A fixed positive gain and bounded derivative suffice on any infinite subsequence.
The critical values at earlier times and the positions of precritical roots are unrestricted. -/
public theorem coverage (s : c ∈ exceptional) (a : 0 < A) (p : 0 < δ)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ Contacts.gain c n) :
    Ample c := by
  by_contra f
  obtain ⟨_,⟨e,y⟩,H⟩ := (h.and_eventually (quiet s f a p)).exists
  exact y.not_gt (H e)

end LastDisk

end
end MandelbrotArea.Periods.Surgery
