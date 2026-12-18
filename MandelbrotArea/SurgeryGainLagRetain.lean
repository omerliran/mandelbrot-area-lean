module

public import MandelbrotArea.SurgeryGainLagRoom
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
# Retention of a uniform bound at density points under a controlled enlargement
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace GainLag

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
open LastDisk
open Margins

public theorem retain (h : ThickAt MandelbrotArea.M c) (p : 0 < δ) (b : 1 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d : ℝ} {j : ℕ}, 0 < d → d ≤ η →
      (∀ z ∈ ball c ((1+2*δ)*d), ‖critical j z‖ ≤ B) →
      ∀ x ∈ ball c ((1+δ)*d), ‖critical j x‖ ≤ 3 := by
  have u := one_pos.trans_le b
  obtain ⟨K,k⟩ := exists_nat_gt ((1+δ)*(2*B)/δ)
  have V := (div_lt_iff₀ p).mp k
  obtain ⟨r,a,G⟩ := h K
  refine ⟨r*(2*B)/δ,by positivity,?_⟩
  intro d j y l F x m
  have T : 0 < δ*d := mul_pos p y
  have D : ball x (δ*d) ⊆ ball c ((1+2*δ)*d) := by
    intro z g
    rw [mem_ball]
    linarith only [dist_triangle z x c,mem_ball.mp g,mem_ball.mp m]
  have S : MapsTo (critical j) (ball x (δ*d)) (closedBall (critical j x) (2*B)) := by
    intro z g
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [F _ (D g),F _ (D (mem_ball_self T))])
  let t := δ*d/(2*B)
  have P : 0 < t := by unfold t;positivity
  have R : t ≤ r := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ p).mp l]
  have E : dist c x ≤ (K:ℝ)*t := by
    unfold t
    rw [dist_comm,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right V y,
      mul_lt_mul_of_pos_right (mem_ball.mp m) (show 0 < 2*B by positivity)]
  obtain ⟨w,W,Z⟩ := G t P R x E
  have L : t < δ*d := div_lt_self T (by linarith only [b])
  have Y := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (critical_entire j).differentiableOn S (mem_ball.mpr (Z.trans_lt L))
  have Q : 2*B/(δ*d)*dist w x ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ T]
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*B)).mp Z]
  rw [dist_comm,dist_eq_norm] at Y
  linarith only [norm_sub_norm_le (critical j x) (critical j w),
    Y,Q,critical_bound W j]

end GainLag

end
end MandelbrotArea.Periods.Surgery
