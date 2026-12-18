module

public import MandelbrotArea.SurgeryInitialTubeGain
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
# Physical logarithmic derivative at a rescaled orbit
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

public lemma speed_eq (h : Window c n w v U₀ R ε) (l : i < n) :
    Rescaling.slope U₀ i = ‖v‖*Rescaling.speed c i w := by
  let Y := fun z : ℂ ↦ w+v*z
  have o := mem_ball_self (x:=(0:ℂ)) h.radius
  have a : HasDerivAt Y v 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul v).const_add w)
  have b := (iterate_entire c i _ (mem_univ (Y 0))).differentiableAt.hasDerivAt.comp 0 a
  have t := (((h.regular _ l _ o).differentiableAt.hasDerivAt.cexp).const_mul
    ((quad c)^[i] w))
  have g : ((quad c)^[i]) ∘ Y =ᶠ[𝓝 0] fun z ↦ (quad c)^[i] w * Complex.exp (U₀ i z) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_,isOpen_ball.mem_nhds o,h.repr _ l⟩
  have e := b.unique (t.congr_of_eventuallyEq g)
  simp only [Y,h.start _ l,mul_zero,add_zero,Complex.exp_zero,one_mul] at e
  have u := congrArg norm e
  rw [norm_mul,norm_mul] at u
  rw [Rescaling.slope,Rescaling.speed,norm_div,← mul_div_assoc,eq_div_iff
    (norm_pos_iff.mpr (h.free _ l)).ne']
  linarith only [u]

public lemma maximum (h : Window c n w v U₀ R ε) (l : j < n)
    (w₀ : Rescaling.slope U₀ j = 1) (a : i < n) :
    Rescaling.speed c i w ≤ Rescaling.speed c j w := by
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h.scale)
  rw [← speed_eq h a,← speed_eq h l,w₀]
  exact h.small _ a

end PeakTube

end
end MandelbrotArea.Periods.Surgery
