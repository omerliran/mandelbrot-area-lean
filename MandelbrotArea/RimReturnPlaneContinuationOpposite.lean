module

public import MandelbrotArea.RimReturnPlaneContinuationLaw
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
# The reflected point obstructs a common identity limit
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
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


public lemma covers (g₁ : Lift c g w n d) (p : 8*dist z w < d)
    (h : 2*dist (g w) x < dist (g z) x) : x ∈ g '' ball w d := by
  by_contra f
  have t : d*‖deriv g w‖/4 ≤ dist x (g w) :=
    le_of_not_gt fun i ↦ f (koebe_quarter' g₁.ana g₁.inj (mem_ball.mpr i))
  have m := (physical_growth g₁.ana g₁.inj p).1
  have k : dist (g z) (g w) ≤ dist (g w) x := by
    rw [dist_comm x] at t
    linarith only [m,t,mul_le_mul_of_nonneg_right p.le (norm_nonneg (deriv g w))]
  linarith only [dist_triangle (g z) (g w) x,h,k]

public lemma forward (s : InfiniteReturns c) (h : IdentityAt l c κ₀ τ₁ x) :
    Tendsto (fun i ↦ (quad c)^[τ₁ i] (critical (κ₀ i) c*x)/critical (κ₀ i) c) l (𝓝 x) := by
  obtain ⟨d,a,p,_,G,j,f⟩ := h
  apply Metric.tendsto_nhds.mpr
  intro ε e
  let r := min d ε
  have b : 0 < r := lt_min p e
  have b₁ : r ≤ d := min_le_left _ _
  have b₂ : r ≤ ε := min_le_right _ _
  let y := ((r/16 : ℝ) : ℂ)+x
  have m : dist y x = r/16 := by
    rw [dist_add_self_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have t := (f y (mem_ball.mpr (by linarith))).dist (tendsto_const_nhds (x:=x))
  have u := (f x (mem_ball_self p)).dist (tendsto_const_nhds (x:=x))
  have a₀ := (u.const_mul 2).eventually_lt t (by rw [dist_self]; linarith)
  filter_upwards [a₀,j] with i z j
  let U := critical (κ₀ i) c
  have v : U ≠ 0 := s.no_center _
  have v₁ := norm_pos_iff.mpr v
  have H := recenter j.1 (z:=U*x) (mul_pos v₁ b)
    (by rw [dist_self,add_zero];exact mul_le_mul_of_nonneg_left b₁ v₁.le)
  have A : 2*dist (G i (U*x)) (U*x) < dist (G i (U*y)) (U*x) := by
    change 2*dist (G i (U*x)/U) x < dist (G i (U*y)/U) x at z
    rwa [Plane.shifted v,Plane.shifted v,← mul_div_assoc,div_lt_div_iff_of_pos_right v₁] at z
  have C : 8*dist (U*y) (U*x) < ‖U‖*r := by
    rw [dilate, mul_left_comm,m]
    exact mul_lt_mul_of_pos_left (by linarith) v₁
  obtain ⟨t,k,h⟩ := covers H C A
  change dist ((quad c)^[τ₁ i] (U*x)/U) x < ε
  rw [← h,H.inv t k,Plane.shifted v,div_lt_iff₀ v₁,mul_comm ε]
  exact (mem_ball.mp k).trans_le (mul_le_mul_of_nonneg_left b₂ v₁.le)

public lemma opposite [l.NeBot] (s : InfiniteReturns c)
    (h : IdentityAt l c κ₀ τ₁ x) (j : IdentityAt l c κ₀ τ₁ (-x)) : x = 0 := by
  have t := forward s h
  have z := forward s j
  obtain ⟨_,_,_,_,_,e,_⟩ := h
  have v : x = -x := by
    apply tendsto_nhds_unique t
    apply z.congr'
    filter_upwards [e] with i a
    obtain ⟨k,b⟩ := Nat.exists_eq_succ_of_ne_zero a.1.pos.ne'
    simp only [b,iterate_succ_apply,mul_neg,quad,neg_sq]
  linear_combination v/2

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
