module

public import MandelbrotArea.RimReturnPlanePunctureFixed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.OpenMapping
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
# Two values cannot be omitted on a domain with countable complement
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
public lemma calm_omits (h : x ∈ calm f) : x ∈ omission f := by
  obtain ⟨r,B,p,F⟩ := h
  refine ⟨(B+1:ℂ),(B+2:ℂ),by intro e; norm_num at e,0,?_⟩
  filter_upwards [ball_mem_nhds x p] with y q n _
  have k := F n _ q
  constructor
  · intro e
    rw [e] at k
    have V := (Complex.re_le_norm _).trans k
    norm_num at V
  intro e
  rw [e] at k
  have V := (Complex.re_le_norm _).trans k
  norm_num at V

public theorem expansion (g : AnalyticOnNhd ℂ f univ)
    (v : ∀ z, f (-z) = f z) (d : deriv f 0 = 0) (u : f 0 ≠ 0)
    (e : f b = 0) : ((omission f)ᶜ).Infinite := by
  intro k
  have o : IsOpenMap f := by
    apply g.is_constant_or_isOpenMap.resolve_left
    rintro ⟨w,h⟩
    exact u (((h 0).trans (h b).symm).trans e)
  obtain ⟨x,m⟩ := fixed g v
  have q := fixed_calm g o v u m k
  have c := whole k.countable
  have A : omission f ⊆ calm f := by
    refine c.subset_of_closure_inter_subset (open_calm _) ⟨x,calm_omits q,q⟩ ?_
    intro y h
    apply propagate g h.2
    intro r p
    obtain ⟨z,t,l⟩ := Metric.mem_closure_iff.mp h.1 r p
    obtain ⟨δ,M,a,F⟩ := t
    exact ⟨z,mem_closedBall.mpr (by rw [dist_comm]; exact l.le),M,
      fun n ↦ F n _ (mem_ball_self a)⟩
  obtain ⟨R,J⟩ := unbounded g d u e
  obtain ⟨D,U⟩ := k.isCompact.exists_bound_of_continuousOn
    (continuousOn_id : ContinuousOn (id : ℂ → ℂ) (omission f)ᶜ)
  let r := max R (max D 0)+1
  have r₀ : 0 < r := by unfold r; linarith only [le_max_right D 0,le_max_right R (max D 0)]
  have r₁ : R < r := by unfold r; linarith only [le_max_left R (max D 0)]
  have r₂ : D < r := by unfold r; linarith only [le_max_left D 0,le_max_right R (max D 0)]
  obtain ⟨M,W⟩ := compact_bound (isCompact_sphere (0:ℂ) r) (f:=f) (by
    intro y t
    apply A
    by_contra n
    rw [mem_sphere,dist_zero_right] at t
    exact r₂.not_ge (t ▸ (show ‖y‖ ≤ D from U y n)))
  obtain ⟨n,z,a,l⟩ := J M
  exact l.not_ge (maximum r₀ ((iterates g n).mono (subset_univ _)) (W n)
    (ball_subset_ball r₁.le a))

public theorem explosion (g : AnalyticOnNhd ℂ f univ)
    (v : ∀ z, f (-z) = f z) (d : deriv f 0 = 0) (u : f 0 ≠ 0)
    (e : f b = 0) : ¬((omission f)ᶜ).Countable := by
  have o : IsOpenMap f := by
    apply g.is_constant_or_isOpenMap.resolve_left
    rintro ⟨w,h⟩
    exact u (((h 0).trans (h b).symm).trans e)
  exact fun h ↦ expansion g v d u e (exceptional_finite o h)

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
