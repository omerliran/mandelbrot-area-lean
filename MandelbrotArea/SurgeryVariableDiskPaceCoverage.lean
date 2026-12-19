module

public import MandelbrotArea.SurgeryVariableDiskPacePeriod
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
# Coverage from repeated deep records of time times a radius power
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

public theorem repeated (d : 0 < D)
    (h : ∃ᶠ n in atTop, ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D) : Ample c := by
  apply infinite_scores d
  intro t
  have y := (t.eventually_all (p:=fun H n ↦ period H ≤ n)).mpr
    (fun H _ ↦ eventually_ge_atTop (period H))
  obtain ⟨n,⟨H,b,q⟩,f⟩ := (h.and_eventually y).exists
  have z := f H q
  omega

public theorem fast_coverage (s : c ∉ attracting) (k : 1 ≤ K)
    (b : 0 < B) (v : 0 ≤ ξ) (w : ξ < 1/2)
    (h : ∀ L : ℝ, 6000 ≤ L → ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧
      Contacts.Deep c n L ∧ Pace c n B ξ) : Ample c := by
  obtain ⟨L,D,l,d,F⟩ := fast_period k b v w
  apply repeated d
  exact ((h L l).and_eventually (eventually_gt_atTop 0)).mono
    fun _ g ↦ F s g.2 g.1.1 g.1.2.1 g.1.2.2

public theorem low_coverage (s : c ∉ attracting) (k : 1 ≤ K)
    (b : 0 < B) (v : 0 ≤ ξ) (w : ξ < 2)
    (h : ∀ L : ℝ, 6000 ≤ L → ∃ᶠ n in atTop, Low c K (n+1) ∧
      Contacts.Deep c n L ∧ Pace c n B ξ) : Ample c := by
  obtain ⟨L,D,l,d,F⟩ := low_period k b v w
  apply repeated d
  exact ((h L l).and_eventually (eventually_gt_atTop 0)).mono
    fun _ g ↦ F s g.2 g.1.1 g.1.2.1 g.1.2.2

public lemma small_pace (s : c ∉ attracting) (v : 0 ≤ ξ) (l : 1 ≤ L) :
    ∀ n : ℕ, Pace c n (1/(2*Real.exp (ξ*Real.log L))) ξ →
      Contacts.Deep c n L ∧ Pace c n 1 ξ := by
  let G := Real.exp (ξ*Real.log L)
  have a : 1 ≤ G := Real.one_le_exp_iff.mpr (mul_nonneg v (Real.log_nonneg l))
  have p : 0 < G := one_pos.trans_le a
  intro n h
  change Pace c n (1/(2*G)) ξ at h
  constructor
  · intro i t
    have y : (i:ℝ)+1 ≤ n := by exact_mod_cast t
    have z := h i t
    rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at z
    have u : Real.log L ≤ stretch c n i := by
      by_contra! d
      have E : Real.exp (ξ*stretch c n i) ≤ G :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left d.le v)
      linarith only [z,mul_le_mul_of_nonneg_right y p.le,
        mul_le_mul_of_nonneg_left E (show 0 ≤ (i:ℝ)+1 by positivity),
        mul_pos (show 0 < (i:ℝ)+1 by positivity) p]
    rw [← Real.exp_le_exp,Real.exp_log (one_pos.trans_le l),Prefix.stretch,
      Real.exp_log (div_pos (norm_pos_iff.mpr (LocalSize.no_zero s i))
        (norm_pos_iff.mpr (LocalSize.no_zero s n))),
      le_div_iff₀ (norm_pos_iff.mpr (LocalSize.no_zero s n))] at u
    exact u
  intro i t
  apply (h i t).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((div_le_one (by positivity)).mpr (by linarith only [a])) (by positivity)) (Real.exp_pos _).le

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
