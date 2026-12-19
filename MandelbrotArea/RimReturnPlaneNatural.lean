module

public import MandelbrotArea.RimReturnPlaneTest
public import MandelbrotArea.RimReturnBarrierPlaneZeros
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
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Local coordinates of a quadratic differential at a regular point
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
public lemma open_image (o : IsOpen S) (g : AnalyticOnNhd ℂ f S) (i : InjOn f S) :
    IsOpen (f '' S) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w,j,rfl⟩
  rw [← (g w j).hasStrictDerivAt.map_nhds_eq (i.deriv_ne_zero o j (g w j))]
  exact Filter.image_mem_map (o.mem_nhds j)

public structure Coordinate (F φ : ℂ → ℂ) (x : ℂ) (S : Set ℂ) : Prop where
  op : IsOpen S
  center : x ∈ S
  zero : φ x = 0
  ana : AnalyticOnNhd ℂ φ S
  inj : InjOn φ S
  slope : ∀ w ∈ S, (deriv φ w)^2 = F w

public theorem coordinate (h : AnalyticOnNhd ℂ F univ) (n : F x ≠ 0) :
    ∃ φ S, Coordinate F φ x S := by
  obtain ⟨r,t,m⟩ := Metric.mem_nhds_iff.mp ((h _ (mem_univ x)).continuousAt.eventually_ne n)
  obtain ⟨f,g,_,q⟩ := (h.mono (subset_univ (ball x r))).exists_root
    (fun _ j ↦ m j) (show 2 ≠ (0:ℕ) by decide)
  obtain ⟨φ,b,w⟩ := g.differentiableOn.isExactOn_ball.with_val_at x 0
  have a : AnalyticOnNhd ℂ φ (ball x r) :=
    DifferentiableOn.analyticOnNhd (fun z j ↦
      (w z j).differentiableAt.differentiableWithinAt) isOpen_ball
  have e (z : ℂ) (j : z ∈ ball x r) : (deriv φ z)^2 = F z := by
    rw [(w z j).deriv, q _ j]
  have p : x ∈ ball x r := mem_ball_self t
  have d : deriv φ x ≠ 0 := fun u ↦ n (by rw [← e x p,u]; simp)
  obtain ⟨R,v,l⟩ := Metric.mem_nhds_iff.mp ((a _ p).hasStrictDerivAt.eventually_left_inverse d)
  refine ⟨φ,ball x R ∩ ball x r,isOpen_ball.inter isOpen_ball,
    ⟨mem_ball_self v,p⟩,b,a.mono inter_subset_right,?_,fun z j ↦ e _ j.2⟩
  intro z j y k E
  exact (Eq.symm (l j.1)).trans ((congrArg _ E).trans (l k.1))

public lemma rigid (h : AnalyticAt ℂ f x) (j : AnalyticAt ℂ g x)
    (d : deriv g x ≠ 0) (e : ∀ᶠ z in 𝓝 x, (deriv f z)^2 = (deriv g z)^2) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ᶠ z in 𝓝 x, f z = a*(g z - g x) + f x := by
  obtain ⟨a,t,w,q⟩ : ∃ a : ℂ, ‖a‖ = 1 ∧ a^2 = 1 ∧ deriv f x = a*deriv g x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e.self_of_nhds with u|u
    · exact ⟨1,by simp,by simp,by simpa using u⟩
    · exact ⟨-1,by simp,by simp,by simpa using u⟩
  have l : deriv f x + a*deriv g x ≠ 0 := by
    rw [q, ← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (norm_pos_iff.mp (by rw [t];norm_num)) d)
  have c := (h.deriv.continuousAt.add (j.deriv.continuousAt.const_mul a)).eventually_ne l
  let F (z : ℂ) := f z - a*g z
  have L : ∀ᶠ z in 𝓝 x, HasDerivAt F 0 z := by
    filter_upwards [c,e,h.eventually_analyticAt,j.eventually_analyticAt] with z b k p r
    have D : deriv f z - a*deriv g z = 0 := by
      apply (mul_eq_zero.mp (show (deriv f z - a*deriv g z)*(deriv f z + a*deriv g z) = 0 by
        rw [mul_comm,← sq_sub_sq,mul_pow,w,one_mul,k,sub_self])).resolve_right b
    rw [← D]
    exact p.differentiableAt.hasDerivAt.sub (r.differentiableAt.hasDerivAt.const_mul a)
  obtain ⟨R,v,k⟩ := Metric.mem_nhds_iff.mp L
  have b (z : ℂ) (m : z ∈ ball x R) : HasDerivAt F 0 z := k m
  refine ⟨a,t,?_⟩
  filter_upwards [ball_mem_nhds x v] with z m
  have B : F z = F x := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x R).isPreconnected
    (fun u i ↦ (b u i).differentiableAt.differentiableWithinAt)
    (fun u i ↦ (b u i).deriv) m (mem_ball_self v)
  dsimp only [F] at B
  linear_combination B

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
