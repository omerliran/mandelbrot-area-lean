module

public import MandelbrotArea.SurgeryPeakTubeStop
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
# An exploding spatial derivative at the last peak on the critical orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace PeakTube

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

public theorem large (b : 1 ≤ K) (A : ℝ) (t : 1 ≤ T) (q : 0 < η) (r : η ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c w : ℂ} {n i j k : ℕ} {d B H L : ℝ},
      c ∉ attracting → Stop c w n i j k d B K H T η L → C ≤ L →
        A < ‖dyn c j‖^2*d := by
  let ε := η/8
  have p : 0 < ε := by unfold ε; positivity
  obtain ⟨J,G⟩ := capacity T p
  obtain ⟨M,u,H⟩ := PhaseTube.floor b t q r
  obtain ⟨C,v,F⟩ := PhaseTube.log_bound p A u G
  refine ⟨C,v,?_⟩
  intro c w n i j k d B H' L s h a
  have l := h.pair.step.stop
  have y := h.pos
  have Y : PhaseTube.Scale c n d K (max 1 (‖critical n c‖^2/d)) :=
    ⟨y,b,le_max_left _ _,h.safe,(div_le_iff₀ y).mp (le_max_right _ _)⟩
  by_contra! e
  apply h.fast.not_ge
  apply le_trans _ a
  apply F y (fun _ e ↦ e.1) h.path.left h.path.cross (iterate_entire c j)
  · intro z v w e
    exact H Y s l (PhaseTube.enlarge r y v (by unfold ε at e;linarith only [mem_ball.mp e]))
  · intro z v w e
    rw [(state c w j).2.deriv]
    have z₀ : w ∈ PhaseTube.region c n (T+1) (η/2) d :=
      PhaseTube.enlarge r y v (by unfold ε at e;linarith only [mem_ball.mp e,mul_pos q y])
    exact unramified fun _ a ↦ PhaseTube.free y (half_pos q) z₀ (a.trans l)
  rwa [(state c c j).2.deriv]

end PeakTube

end
end MandelbrotArea.Periods.Surgery
