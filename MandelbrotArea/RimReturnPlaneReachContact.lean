module

public import MandelbrotArea.RimReturnPlaneReachHit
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
# A frontier reaching bounded values requires a short contact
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
namespace Reach

public theorem obstruction (L : Ultrafilter ι) (s : InfiniteReturns c)
    (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (a : Holomorphic (L:Filter ι) (forms c κ₀ Z₀) D) (d : z ∈ D)
    (v : z ∈ frontier (regularSet (L:Filter ι) (forms c κ₀ Z₀)))
    (j : z ∈ reaches (L:Filter ι) c κ₀ (regularSet (L:Filter ι) (forms c κ₀ Z₀))) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      ∀ᶠ i in (L:Filter ι), ¬Short c (κ₀ i) z t := by
  rw [regularSet_open.frontier_eq] at v
  obtain ⟨S,w,k,r,u,g⟩ := j
  obtain ⟨C,h⟩ := BoundedOn.compact k w
  obtain ⟨X₀,_,N⟩ := T.budgets
  obtain ⟨M,b⟩ := k.isBounded.subset_ball 0
  let R := max 1 M
  have e : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have f := q.mul_const R
  rw [zero_mul] at f
  have y : z ∈ Sᶜ := fun l ↦ v.2 (w l)
  obtain ⟨t,p,i⟩ := Metric.isOpen_iff.mp k.isClosed.isOpen_compl _ y
  have W : Blocked (L:Filter ι) c κ₀ (fun i ↦ physical (critical (κ₀ i) c) S) z := by
    apply boundary (C:=R^2*π*max 0 C) L s T q a d v.1 v.2 (half_pos p)
    filter_upwards [h,f.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 4))] with n m l
    have q₀ := norm_pos_iff.mpr (s.no_center (κ₀ n))
    obtain ⟨h₀,h₁,h₂⟩ := physical_mass (N n).integrable k q₀ e
      (b.trans (ball_subset_ball (le_max_right _ _))) l m
    exact ⟨h₀,h₁,h₂,physical_disjoint q₀ ((closedBall_subset_ball (half_lt_self p)).trans i)⟩
  refine ⟨r,u,fun t l h ↦ ?_⟩
  filter_upwards [g,W t t l l] with n i w a
  exact w (i.fast h a)

public theorem short_contact (L : Ultrafilter ι) (s : InfiniteReturns c)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (v : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r → ∀ᶠ i in (L:Filter ι), ¬Short c (κ₀ i) z t)
    (p : 0 < δ) (m : ∀ᶠ i in (L:Filter ι), z ∈ patch c (κ₀ i) (1/δ)) :
    contact (L:Filter ι) c κ₀ (fun k n ↦ n ≤ k) (δ/8) z := by
  obtain ⟨r,b,h⟩ := v
  have E (n : ℕ) := h (min (resolution n) r) (lt_min (resolution_pos _) b) (min_le_right _ _)
  obtain ⟨J,g,a⟩ := diagonal_choice E q (fun i ↦ norm_pos_iff.mpr (s.no_center _))
  have k : Tendsto (fun i ↦ min (resolution (J i)) r) (L:Filter ι) (𝓝 0) := by
    simpa only [Function.comp_apply,min_eq_left b.le] using (resolution_lim.comp g).min (tendsto_const_nhds (x:=r))
  obtain ⟨w,_,_,f,H⟩ := radius (x:=z) (V₁:=fun _ ↦ z) (t:=0) L s p k
    (fun _ ↦ lt_min (resolution_pos _) b) tendsto_const_nhds
    ((m.and a).mono fun _ b ↦ ⟨z,mem_sphere.mpr (dist_self _),room b.1,b.2⟩)
  rwa [dist_eq_zero.mp f] at H

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
