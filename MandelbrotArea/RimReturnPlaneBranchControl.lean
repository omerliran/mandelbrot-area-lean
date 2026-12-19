module

public import MandelbrotArea.RimReturnPlaneBranchUniform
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

/-!
# Bounded images propagate on a small disk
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Branch
open scoped ComplexConjugate
variable {σ₀ : Type} [Fintype σ₀] {D₁ : σ₀ → ℂ → ℂ} {y₁ : Fin 6 → ℂ}
private lemma small_disk (a : AnalyticOnNhd ℂ g univ) (u : ‖g x‖ ≤ T)
    (d : ∀ y ∈ ball x r, ‖g y‖ ≤ T+1 → ‖deriv g y‖ ≤ A)
    (p : 0 < A) (w : A*r ≤ 1) (m : z ∈ ball x r) : ‖g z‖ ≤ T+1 := by
  by_contra! V
  let S := {y : ℂ | T+1 ≤ ‖g y‖}
  have t : Continuous g := continuous_iff_continuousAt.mpr fun z ↦
    (a z (mem_univ _)).continuousAt
  have s : IsClosed S := isClosed_le continuous_const t.norm
  obtain ⟨y,h,k⟩ := s.exists_infDist_eq_dist ⟨z,V.le⟩ x
  change T+1 ≤ ‖g y‖ at h
  have j : 0 < dist x y := dist_pos.mpr (fun e ↦ by subst y; linarith)
  have l : dist x y < r := by
    rw [← k]
    apply lt_of_le_of_lt (infDist_le_dist_of_mem (show z ∈ S from V.le))
    rw [dist_comm]
    exact mem_ball.mp m
  have Q : ball x (dist x y) ⊆ {y : ℂ | ‖g y‖ ≤ T+1} := by
    intro v e
    change ‖g v‖ ≤ T+1
    by_contra! H
    have K := infDist_le_dist_of_mem (x:=x) (show v ∈ S from H.le)
    rw [k,dist_comm x v] at K
    exact (mem_ball.mp e).not_ge K
  have B := closure_minimal Q (isClosed_le t.norm continuous_const)
  rw [closure_ball x j.ne'] at B
  have P := (convex_closedBall x (dist x y)).norm_image_sub_le_of_norm_deriv_le
    (f:=g) (𝕜:=ℂ) (fun z _ ↦ (a _ (mem_univ z)).differentiableAt)
    (fun z e ↦ d z (closedBall_subset_ball l e) (B e))
    (mem_closedBall_self j.le) (show y ∈ closedBall x (dist x y) by
      rw [mem_closedBall,dist_comm])
  rw [← dist_eq_norm y x,dist_comm y x] at P
  linarith only [h,u,P,w,mul_lt_mul_of_pos_left l p,norm_sub_norm_le (g y) (g x)]

public lemma control (l : Injective y₁) (p : 0 < r) (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x z : ℂ} {g : ℂ → ℂ},
    AnalyticOnNhd ℂ g univ → (∀ y ∈ ball c r, RamifiedAt y₁ g y) →
    x ∈ ball c δ → ‖g x‖ ≤ T → z ∈ ball c δ → ‖g z‖ ≤ T+1 := by
  obtain ⟨A,q,D⟩ := derivative l (show 0 < r/4 by positivity) (T+1)
  let δ := min (r/4) (1/(2*A))
  have k : δ ≤ r/4 := min_le_left _ _
  have L : A*(2*δ) ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*A)).mp
      (show δ ≤ 1/(2*A) from min_le_right _ _)]
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro c x z g a h w u m
  apply small_disk a u _ q L
  · rw [mem_ball] at w m ⊢
    linarith only [dist_triangle z c x,dist_comm c x,w,m]
  intro y v i
  refine D (a.mono (subset_univ _)) (fun b j ↦ h b ?_) i
  rw [mem_closedBall] at j
  rw [mem_ball] at v w ⊢
  linarith only [j,v,w,k,dist_triangle b y c,dist_triangle y x c]

private lemma hits (k : x ∉ omission f) (d : a ≠ b) (p : 0 < δ) :
    ∃ y ∈ ball x δ, ∃ n : ℕ, f^[n] y = a ∨ f^[n] y = b := by
  by_contra! u
  apply k
  refine ⟨a,b,d,0,?_⟩
  filter_upwards [ball_mem_nhds x p] with y e n _
  exact ⟨fun q ↦ (u y e n).1 q,fun q ↦ (u y e n).2 q⟩

/-- Near a point of non-omission it is impossible to have the same
six totally ramified values for all iterates. -/
public theorem spreads (l : Injective y₁) (g : AnalyticOnNhd ℂ f univ)
    (v : ∀ z, f (-z) = f z) (u : f 0 ≠ 0) (p : 0 < r)
    (h : ∀ y ∈ ball x r, ∀ n : ℕ, RamifiedAt y₁ (f^[n]) y) :
    x ∈ omission f := by
  by_contra k
  obtain ⟨b,t⟩ := fixed g v
  have i : b ≠ -b := by
    intro e
    have a : b = 0 := (mul_eq_zero.mp (show 2*b = 0 by rw [two_mul,← sub_neg_eq_add,← e,
      sub_self])).resolve_left two_ne_zero
    exact u (a ▸ t)
  obtain ⟨δ,q,D⟩ := control l p ‖b‖
  obtain ⟨y,m,n,j⟩ := hits k i q
  have e : f^[n+1] y = b := by
    rw [iterate_succ_apply']
    rcases j with w|w <;> simp only [w,v,t]
  apply k
  refine ⟨(‖b‖+2:ℂ),(‖b‖+3:ℂ),by intro j; norm_num at j,n+1,?_⟩
  filter_upwards [ball_mem_nhds x q] with z w N s
  have E : f^[N] y = b := by
    rw [← Nat.sub_add_cancel s,iterate_add_apply,e,IsFixedPt.iterate t]
  have W := D (iterates g N) (fun w a ↦ h w a N) m (by rw [E]) w
  have K := (Complex.re_le_norm _).trans W
  constructor <;> intro J <;> rw [J] at K <;> norm_num at K

end Branch

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
