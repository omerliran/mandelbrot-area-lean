module

public import MandelbrotArea.SurgeryRootFloorRecord
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Affine.Convex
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
# First crossing of a sphere by the image of a segment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RootFloor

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

public theorem travel (h : AnalyticOnNhd ℂ g disk) (t : v ∈ disk)
    (a : g v = c) (p : 0 < R) (e : R ≤ dist (g 0) c)
    (q : ∀ z ∈ disk, dist (g z) c ≤ R → ‖deriv g z‖ ≤ B) :
    R < 2*B := by
  let X := closedBall (0:ℂ) ‖v‖
  let F := fun z ↦ dist (g z) c
  have i : X ⊆ disk := closedBall_subset_ball (mem_ball_zero_iff.mp t)
  have f : ContinuousOn F X := by
    simp only [F,dist_eq_norm]
    exact ((h.continuousOn.mono i).sub continuousOn_const).norm
  have b : v ∈ X := mem_closedBall_zero_iff.mpr le_rfl
  have j : F v = 0 := by simp [F,a]
  have K : IsCompact (X ∩ F ⁻¹' {R}) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (f.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      inter_subset_left
  obtain ⟨u,m,r⟩ := (convex_closedBall (0:ℂ) ‖v‖).isPreconnected.intermediate_value b
    (mem_closedBall_self (norm_nonneg _)) f (show R ∈ Icc (F v) (F 0) from
      ⟨j.trans_le p.le,e⟩)
  obtain ⟨w,⟨l,L⟩,d⟩ := K.exists_isMinOn ⟨u,m,r⟩
    (continuous_const.dist continuous_id : Continuous (dist v)).continuousOn
  change F w = R at L
  have Y := (convex_closedBall (0:ℂ) ‖v‖).segment_subset b l
  have Z (z) (k : z ∈ segment ℝ v w) : F z ≤ R := by
    by_contra! s
    have o : z ≠ w := fun E ↦ s.ne ((congrArg F E).trans L).symm
    obtain ⟨y,n,V⟩ := (convex_segment v z).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (f.mono ((convex_closedBall (0:ℂ) ‖v‖).segment_subset b (Y k)))
      (show R ∈ Icc (F v) (F z) from ⟨j.trans_le p.le,s.le⟩)
    have H : dist v w ≤ dist v y :=
      d (show y ∈ X ∩ F ⁻¹' {R} from
        ⟨(convex_closedBall (0:ℂ) ‖v‖).segment_subset b (Y k) n,V⟩)
    linarith only [H,dist_add_dist_of_mem_segment n,dist_add_dist_of_mem_segment k,
      dist_pos.mpr o,dist_nonneg (x:=y) (y:=z)]
  have z := (convex_segment v w).norm_image_sub_le_of_norm_deriv_le
    (fun _ m ↦ (h _ (i (Y m))).differentiableAt)
    (fun _ m ↦ q _ (i (Y m)) (Z _ m)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  change dist (g w) c = R at L
  rw [a,← dist_eq_norm,L,← dist_eq_norm] at z
  have P : 0 < B := pos_of_mul_pos_left (p.trans_le z) dist_nonneg
  have Q : dist w v < 2 := by
    linarith only [dist_triangle w 0 v,mem_ball.mp (i l),
      show dist (0:ℂ) v < 1 by rw [dist_comm]; exact mem_ball.mp t]
  exact z.trans_lt (by rw [mul_comm (2:ℝ)]; exact mul_lt_mul_of_pos_left Q P)

end RootFloor

end
end MandelbrotArea.Periods.Surgery
