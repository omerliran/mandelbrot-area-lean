module

public import MandelbrotArea.SurgeryLastDiskTail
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
# A terminal root forced into the scale of the shifted orbit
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

public theorem inside (a : 4096 ≤ A) (x₀ : dist x c ≤ r^2)
    (p : A*r*‖deriv ((quad c)^[k]) x‖ < 1)
    (t : A*‖(quad c)^[k] x‖*‖deriv ((quad c)^[k]) x‖ < 1)
    (v : (quad c)^[k] y = 0)
    (h : 1 < 32*dist y c*‖dyn c k‖^2)
    (I : InjOn ((quad c)^[k]) (ball c (2048*dist y c))) (q : 0 < r) :
    dist y c ≤ r^2 := by
  by_contra! e
  let R := dist y c
  let D := ‖deriv ((quad c)^[k]) x‖
  have b : 0 < R := (sq_pos_of_pos q).trans e
  have d : 0 ≤ D := norm_nonneg _
  have W : ball x (128*R) ⊆ ball c (2048*dist y c) :=
    ball_subset_ball' (by change 128*R+dist x c ≤ 2048*R; linarith only [x₀,b,show r^2 < R from e])
  have V := I.mono W
  have X : ‖dyn c k‖ ≤ 2*D := by
    have J := (physical_growth ((iterate_entire c k).mono (subset_univ _)) V
      (z:=c) (by rw [dist_comm];linarith only [x₀,b,show r^2 < R from e])).2
    rwa [(state c c k).2.deriv] at J
  change 1 < 32*R*‖dyn c k‖^2 at h
  have g : 1 < 128*R*D^2 := by
    linarith only [h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) X 2) b.le]
  have L : 2*r^2 < R := by
    by_contra! e'
    change A*r*D < 1 at p
    have Z : 4096*r*D ≤ 1 := by
      linarith only [p,mul_le_mul_of_nonneg_right a (mul_nonneg q.le d)]
    linarith only [pow_le_pow_left₀ (by positivity) Z 2,g,
      mul_le_mul_of_nonneg_right e' (sq_nonneg D)]
  have K : R/2*D/4 ≤ ‖(quad c)^[k] x‖ := by
    by_contra! z
    have F : (0:ℂ) ∈ ball ((quad c)^[k] x) (R/2*D/4) := by
      rw [mem_ball,dist_zero_left];exact z
    have J : ball x (R/2) ⊆ ball x (128*R) := ball_subset_ball (by linarith only [b])
    obtain ⟨w,l,u⟩ := koebe_quarter' ((iterate_entire c k).mono (subset_univ _))
      (V.mono J) F
    have E : y ∈ ball x (128*R) := by
      rw [mem_ball]
      have Y : dist y x ≤ R+dist x c := dist_triangle_right _ _ _
      linarith only [Y,L,x₀,b]
    have g' := V (J l) E (u.trans v.symm)
    rw [g'] at l
    have Y : R ≤ dist y x+dist x c := dist_triangle _ _ _
    linarith only [mem_ball.mp l,Y,x₀,L]
  change A*‖(quad c)^[k] x‖*D < 1 at t
  linarith only [t,g,mul_le_mul_of_nonneg_right K d,
    mul_le_mul_of_nonneg_right a (mul_nonneg (norm_nonneg ((quad c)^[k] x)) d)]

end LastDisk

end
end MandelbrotArea.Periods.Surgery
