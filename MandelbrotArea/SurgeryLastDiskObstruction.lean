module

public import MandelbrotArea.SurgeryLastDiskExclude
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
# Excluding the short terminal interval forced by a failed fixed gain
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

public lemma site (s : c ∉ attracting)
    (p : 0 < r) (a : 4096 ≤ A) (b : width ≤ A) (h : PeakTube.Site c k r A) :
    Clear c k r ∧ (∃ y, (quad c)^[k] y = 0 ∧ dist y c ≤ r^2) ∧
      1 < 32*r^2*‖dyn c k‖^2 := by
  obtain ⟨y,e,u,V⟩ := h.mark
  have d : 0 < dist y c := dist_pos.mpr fun t ↦ by
    rw [t,← critical_eq] at e
    exact LocalSize.no_zero s k e
  have z : dist y c ≤ r^2 := by
    have W : 1 ≤ A^2 := one_le_pow₀ (by linarith only [a]) (n:=2)
    linarith only [u,le_mul_of_one_le_left d.le W]
  have H : Rescaling.Branch c (k+1) k 32 (64*dist y c) := by
    refine ⟨by positivity,le_rfl,Nat.lt_succ_self _,V.mono (ball_subset_ball ?_),
      y,e,by linarith only [d]⟩
    linarith only [mul_le_mul_of_nonneg_right a d.le,d]
  refine ⟨⟨p,fun _ l _ y ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right b (sq_nonneg r))
    (h.clear _ l _ y)⟩,⟨_,e,z⟩,?_⟩
  linarith only [H.gain (no_short_of_out s _),
    mul_le_mul_of_nonneg_right z (sq_nonneg ‖dyn c k‖)]

public theorem impossible :
    ∃ B : ℝ, 4096 ≤ B ∧ ∀ {c : ℂ} {n j k : ℕ}, c ∉ attracting → ¬ PeakTube.Turn c n j k B := by
  obtain ⟨A,a,H⟩ := exclude
  let B := max A width
  have u : A ≤ B := le_max_left _ _
  have b := a.trans u
  refine ⟨B,b,?_⟩
  intro c n j k s t
  obtain ⟨Q,Y,V⟩ := site s (norm_pos_iff.mpr (LocalSize.no_zero s j)) b
    (le_max_right _ _) t.site
  apply H s (x:=critical (j+1) c)
  refine ⟨Q,Y,V,(square_distance _ _).le,PeakTube.decrease u t.input,?_⟩
  rw [PeakTube.terminal_value t.time]
  exact PeakTube.decrease u t.output

end LastDisk

end
end MandelbrotArea.Periods.Surgery
