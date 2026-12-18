module

public import MandelbrotArea.SurgeryPeakTubeLoss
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
# The last inverse cannot cover both marked positions in a protected disk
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

public lemma terminal_value (p : j+1+k = n) :
    (quad c)^[k] (critical (j+1) c) = critical n c := by
  rw [critical_eq,← iterate_add_apply,Nat.add_comm,p,critical_eq]

public lemma blocked (s : c ∈ exceptional) (h : Rescaling.Two c w n B i j k)
    (p : 4096*‖critical j c‖*‖deriv ((quad c)^[k]) (critical (j+1) c)‖ < 1)
    (t : 4096*‖critical n c‖*‖deriv ((quad c)^[k]) (critical (j+1) c)‖ < 1) :
    ¬InjOn ((quad c)^[k]) (ball (critical (j+1) c)
      (16*(sqsize c w j+‖critical j c‖^2))) := by
  intro V
  let z := critical (j+1) c
  let a := ‖deriv ((quad c)^[k]) z‖
  have a₀ : 0 ≤ a := norm_nonneg _
  let R := sqsize c w j
  have r : 0 < R := h.radius_pos
  have x : dist c z = ‖critical j c‖^2 := (dist_comm _ _).trans (square_distance _ _)
  have X : ‖dyn c k‖ ≤ 2*a := by
    have D := (physical_growth ((iterate_entire c k).mono (subset_univ _)) V
      (z:=c) (by rw [x];linarith only [h.radius_pos,sq_nonneg ‖critical j c‖])).2
    rwa [(state c c k).2.deriv] at D
  have g : 1 < 128*R*a^2 := by
    linarith only [h.origin_lower s,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) X 2) r.le]
  have L : 2*‖critical j c‖^2 < R := by
    by_contra! e
    have U := pow_le_pow_left₀ (by positivity)
      (show 4096*‖critical j c‖*a ≤ 1 from p.le) 2
    linarith only [U,g,mul_le_mul_of_nonneg_right e (sq_nonneg a)]
  obtain ⟨Y,u⟩ := terminal_zero h.root h.index
  have H : (quad c)^[k] z = critical n c := terminal_value h.index
  have J : ball z (R/2) ⊆ ball z (16*(sqsize c w j+‖critical j c‖^2)) :=
    ball_subset_ball (by change R/2 ≤ 16*(R+_);linarith only [r,sq_nonneg ‖critical j c‖])
  have K : R/2*a/4 ≤ ‖critical n c‖ := by
    by_contra! e
    have F : (0:ℂ) ∈ ball ((quad c)^[k] z) (R/2*a/4) := by
      rw [mem_ball,dist_zero_left,H]
      exact e
    obtain ⟨y,l,w₀⟩ := koebe_quarter' ((iterate_entire c k).mono (subset_univ _))
      (V.mono J) F
    have I : (quad c)^[j+1] w ∈ ball z (16*(sqsize c w j+‖critical j c‖^2)) := by
      rw [mem_ball]
      linarith only [dist_triangle ((quad c)^[j+1] w) c z,u,x,h.radius_pos,sq_nonneg ‖critical j c‖]
    have b := V (J l) I (w₀.trans Y.symm)
    rw [b] at l
    rw [dist_comm c] at x
    change dist _ _ = R at u
    linarith only [mem_ball.mp l,u,x,L,dist_triangle ((quad c)^[j+1] w) z c]
  change 4096*‖critical n c‖*a < 1 at t
  linarith only [t,g,mul_le_mul_of_nonneg_right K a₀]

end PeakTube

end
end MandelbrotArea.Periods.Surgery
