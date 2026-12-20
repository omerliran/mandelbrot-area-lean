module

public import MandelbrotArea.RimReturnPlaneOrderedCritical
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
# Commuting return times exclude opposite identity germs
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
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}

open Continuation

/-- An inverse identity germ controls the forward iterate on moving inputs. -/
public lemma forward_moving [l.NeBot] (s : InfiniteReturns c)
    (h : IdentityAt l c κ₀ τ₁ x) (d₁ : Tendsto P₀ l (𝓝 x)) :
    Tendsto (fun i ↦ (quad c)^[τ₁ i] (critical (κ₀ i) c*P₀ i)/critical (κ₀ i) c)
      l (𝓝 x) := by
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
  have t := (f y (mem_ball.mpr (by linarith))).dist d₁
  have u := (f x (mem_ball_self p)).dist d₁
  have a₀ := (u.const_mul 2).eventually_lt t (by rw [dist_self]; linarith)
  filter_upwards [a₀,j] with i z j
  let U := critical (κ₀ i) c
  have v : U ≠ 0 := s.no_center _
  have v₁ := norm_pos_iff.mpr v
  have H := recenter j.1 (z:=U*x) (mul_pos v₁ b)
    (by rw [dist_self,add_zero];exact mul_le_mul_of_nonneg_left b₁ v₁.le)
  have A : 2*dist (G i (U*x)) (U*P₀ i) < dist (G i (U*y)) (U*P₀ i) := by
    change 2*dist (G i (U*x)/U) (P₀ i) < dist (G i (U*y)/U) (P₀ i) at z
    rwa [Plane.shifted v,Plane.shifted v,← mul_div_assoc,div_lt_div_iff_of_pos_right v₁] at z
  have C : 8*dist (U*y) (U*x) < ‖U‖*r := by
    rw [Continuation.dilate, mul_left_comm,m]
    exact mul_lt_mul_of_pos_left (by linarith) v₁
  obtain ⟨t,k,h⟩ := covers H C A
  change dist ((quad c)^[τ₁ i] (U*P₀ i)/U) x < ε
  rw [← h,H.inv t k,Plane.shifted v,div_lt_iff₀ v₁,mul_comm ε]
  exact (mem_ball.mp k).trans_le (mul_le_mul_of_nonneg_left b₂ v₁.le)

public lemma reflected_moving [l.NeBot] (s : InfiniteReturns c)
    (h : IdentityAt l c κ₀ τ₁ x) (d₁ : Tendsto P₀ l (𝓝 (-x))) :
    Tendsto (fun i ↦ (quad c)^[τ₁ i] (critical (κ₀ i) c*P₀ i)/critical (κ₀ i) c)
      l (𝓝 x) := by
  have m := d₁.neg
  rw [neg_neg] at m
  apply (forward_moving s h m).congr'
  obtain ⟨_,_,_,_,_,e,_⟩ := h
  filter_upwards [e] with i a
  obtain ⟨k,b⟩ := Nat.exists_eq_succ_of_ne_zero a.1.pos.ne'
  simp only [b,iterate_succ_apply,mul_neg,quad,neg_sq]

/-- Reflection is incompatible with identity germs even for unrelated
sequences of durations. This uses commutativity of the two iterates. -/
public theorem opposite_times [l.NeBot] (s : InfiniteReturns c)
    (h : IdentityAt l c κ₀ τ₁ x) (g : IdentityAt l c κ₀ ν₀ (-x)) : x = 0 := by
  have m := reflected_moving s h (Continuation.forward s g)
  have w := Continuation.forward s h
  have w₀ : Tendsto (fun i ↦ (quad c)^[τ₁ i] (critical (κ₀ i) c*x)/critical (κ₀ i) c)
      l (𝓝 (- -x)) := by simpa only [neg_neg] using w
  have t := reflected_moving s g w₀
  have V : x = -x := by
    apply tendsto_nhds_unique m
    apply t.congr'
    obtain ⟨_,_,_,_,_,e,_⟩ := g
    filter_upwards [e] with i a
    have H := s.no_center (κ₀ i)
    simp only [mul_div_cancel₀ _ H,← iterate_add_apply]
    rw [add_comm]
    obtain ⟨k,b⟩ := Nat.exists_eq_succ_of_ne_zero a.1.pos.ne'
    simp only [b,iterate_add_apply,iterate_succ_apply,mul_neg,quad,neg_sq]
  linear_combination V/2

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
