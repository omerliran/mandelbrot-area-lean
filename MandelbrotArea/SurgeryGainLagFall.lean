module

public import MandelbrotArea.SurgeryGainLagAnnulus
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
# A gain away from the origin forces any prescribed further drop in bounded time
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

public theorem fall (s : InfiniteReturns c) (p : 0 < δ) (e : 0 < ε) (q : 0 < τ) :
    ∃ N : ℕ, ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ε ≤ ‖critical n c‖ →
      proximity c (n+N) < τ*proximity c n := by
  let u := min (τ/4) (1/2)
  have v : 0 < u := lt_min (by positivity) (by norm_num)
  have w : u < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨B,_,F⟩ := after_bound s.exceptional_mem (half_pos p) 0
  obtain ⟨η,t,J⟩ := propagate (show 0 < δ/4 by positivity) v w e (B+2)
  obtain ⟨r,N,a,G⟩ := uniform s t
  have b := s.exceptional_mem.2
  refine ⟨N,?_⟩
  filter_upwards [shrink b p (half_pos a),eventually_ge_atTop 2] with n V l g y
  by_contra! H
  let d := proximity c n
  let z := (central (closest c n)).val
  have D : 0 < d := proximity_pos b _
  have K : Schottky.clear c ((1+2*(δ/2))*d) n := by
    rw [show (1:ℝ)+2*(δ/2) = 1+δ by ring]
    intro x m i j
    exact gap_clear c (n-1) _ (ball_subset_ball (margin b g) m) i (by omega)
  have T : Schottky.clear c (2*(2*(u*d))) (n+N+1) := by
    intro x m
    exact gap_clear c (n+N) _ (ball_subset_ball
      (show 2*(2*(u*d)) ≤ proximity c (n+N) by
        apply le_trans _ H
        change _ ≤ τ*d
        linarith only [mul_le_mul_of_nonneg_right (show u ≤ τ/4 from min_le_left _ _) D.le]) m)
  have I : 2*(u*d) < r := by
    have h : d < r/2 := V g
    linarith only [h,mul_lt_of_lt_one_left D w]
  have X := G (show 0 < 2*(u*d) by positivity) I T (by omega : 0 < n) (by omega)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at X
  have M := J (f:=fun x ↦ critical n x-critical n c) D (dist_comm z c)
    (fun x _ ↦ ((critical_entire _).analyticAt x).sub analyticAt_const)
    (fun x h ↦ (norm_sub_le _ _).trans (add_le_add
      (F l D K x (closedBall_subset_ball
        (by linarith only [mul_pos p D] : (1+δ/4)*d < (1+δ/2)*d)
        (sphere_subset_closedBall h)))
      (critical_bound s.exceptional_mem.1 n)))
    (fun x h ↦ by rw [← dist_eq_norm]; exact X x h)
  have Y : critical n z = 0 := by
    have j := (central_hit (closest c n)).hit
    rwa [(gap_at_gain b (p.trans_le g)).1,Nat.add_sub_cancel] at j
  rw [Y,zero_sub,norm_neg] at M
  exact y.not_gt M

end GainLag

end
end MandelbrotArea.Periods.Surgery
