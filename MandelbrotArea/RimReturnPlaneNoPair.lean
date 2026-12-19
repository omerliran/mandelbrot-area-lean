module

public import MandelbrotArea.RimReturnPlaneSuppress
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Excluding all finite targets at regular source points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
public theorem Flow.no_pair (p : Flow U f H a) (q : Clear U f) (u : Fills U)
    (n : x ∉ U) (h : H x ≠ 0) : ¬Pair U f x y := by
  intro c
  have E := p.pair_zero q u n h c
  obtain ⟨r,t,b⟩ := p.isolated y
  let φ (z : ℂ) := if dist z y < r then z-y else 0
  have g : ∀ᶠ z in 𝓝 x, z ∈ U → AnalyticAt ℂ φ (f z) := by
    have I : ∀ w ∈ sphere y r, ¬Pair U f x w := by
      intro w m e
      exact b _ (sphere_subset_closedBall m)
        (dist_pos.mp ((mem_sphere.mp m).symm ▸ t)) (p.pair_zero q u n h e)
    filter_upwards [Pair.avoid (isCompact_sphere _ _) I] with z j k
    rcases lt_or_gt_of_ne (mt mem_sphere.mpr (j k)) with l|l
    · apply (analyticAt_id.sub (analyticAt_const (v:=y))).congr
      filter_upwards [(continuous_id.dist (continuous_const (y:=y))).continuousAt.eventually
        (gt_mem_nhds l)] with w s
      exact (ite_eq_left s).symm
    · apply (analyticAt_const (v:=(0:ℂ))).congr
      filter_upwards [(continuous_id.dist (continuous_const (y:=y))).continuousAt.eventually
        (lt_mem_nhds l)] with w s
      exact (ite_eq_right (not_lt.mpr (le_of_lt s))).symm
  have M : ∀ᶠ z in 𝓝 x, z ∈ U → φ (f z) = 0 := by
    apply p.suppress u n h g
    intro w j d ε e
    have A : ∀ v ∈ closedBall y r \ ball y ε, ¬Pair U f w v := by
      intro v m l
      exact b v m.1 (fun z ↦ m.2 (z.symm ▸ mem_ball_self e)) (p.pair_zero q u j d l)
    filter_upwards [Pair.avoid ((isCompact_closedBall _ _).diff isOpen_ball) A] with z l i
    dsimp only [φ]
    split
    next P =>
      rw [← dist_eq_norm]
      by_contra Z
      exact l i ⟨mem_closedBall.mpr P.le,mt mem_ball.mp Z⟩
    next => rwa [norm_zero]
  obtain ⟨z,j,⟨v,k⟩,l⟩ := c.hit
    (show {z | (z ∈ U → φ (f z) = 0) ∧ H z ≠ 0} ∈ 𝓝 x from
      M.and ((p.entire _ (mem_univ _)).continuousAt.eventually_ne h)) (ball_mem_nhds _ t)
  have V : f z = y := sub_eq_zero.mp (by simpa [φ,mem_ball.mp l] using v j)
  exact mul_ne_zero p.scale k (by rw [← p.balance _ j,V,E,mul_zero])

public theorem Flow.boundary (p : Flow U f H a) (q : Clear U f) (u : Fills U)
    (m : x ∈ closure U) (n : x ∉ U) : H x = 0 := by
  by_contra h
  have j : ∀ᶠ z in 𝓝 x, z ∈ U → f z ≠ 0 := by
    filter_upwards [Pair.avoid (isCompact_singleton (x:=(0:ℂ)))
      (fun _ _ ↦ p.no_pair q u n h)] with z d g
    exact fun e ↦ d g (mem_singleton_iff.mpr e)
  have l : ∀ᶠ z in 𝓝 x, z ∈ U → (f z)⁻¹ = 0 := by
    refine p.suppress (φ:=fun z ↦ z⁻¹) u n h ?_ ?_
    · filter_upwards [j] with z e b
      exact analyticAt_id.fun_inv (e b)
    · intro y s e ε d
      filter_upwards [Pair.avoid (isCompact_closedBall (0:ℂ) ε⁻¹)
        (fun _ _ ↦ p.no_pair q u s e)] with z w i
      rw [norm_inv]
      have T := w i
      rw [mem_closedBall,dist_zero_right,not_le] at T
      exact (inv_lt_comm₀ (lt_trans (inv_pos.mpr d) T) d).mpr T
  obtain ⟨z,v,t⟩ := ((mem_closure_iff_frequently.mp m).and_eventually (j.and l)).exists
  exact inv_ne_zero (t.1 v) (t.2 v)

/-- An analytic limit satisfying the pullback identity on a connected
domain with filled disks and clear circles is defined on the whole plane. -/
public theorem Flow.plane (p : Flow U f H a) (q : Clear U f) (u : Fills U)
    (c : IsPreconnected U) (s : w ∈ U) : U = univ := by
  apply eq_univ_of_forall
  intro y
  by_contra b
  obtain ⟨x,_,m,n⟩ := touch p.op isPreconnected_univ ⟨w,mem_univ _,s⟩ (mem_univ _) b
  obtain ⟨r,v,g⟩ := p.isolated x
  have t := lt_min v (dist_pos.mpr (show w ≠ x from fun l ↦ n (l ▸ s)))
  obtain ⟨R,d,l⟩ := exists_between t
  obtain ⟨z,j,k⟩ := radius_hit c m s d (lt_min_iff.mp l).2
  have K : sphere x R ⊆ U := by
    refine (isPreconnected_sphere (by simp) _ _).subset_of_closure_inter_subset
      p.op ⟨z,k,j⟩ ?_
    intro y h
    by_contra E
    have e := mem_sphere.mp h.2
    exact g _ (mem_closedBall.mpr (e.trans_le (lt_min_iff.mp l).1.le))
      (dist_pos.mp (e.symm ▸ d)) (p.boundary q u h.1 E)
  obtain ⟨z,h,nh⟩ := u.missing n d
  exact nh (K h)

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
