module

public import MandelbrotArea.RimReturnPlaneFlightEnclosure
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
# Detecting every obstruction off the limiting set as a flight contact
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
/-- Select one resolution tending to zero when all fixed resolutions eventually work. -/
public lemma diagonal_choice {P : ι → ℕ → Prop} (e : ∀ n, ∀ᶠ i in l, P i n)
    (h : Tendsto r₁ l (𝓝 0)) (p : ∀ i, 0 < r₁ i) :
    ∃ J : ι → ℕ, Tendsto J l atTop ∧ ∀ᶠ i in l, P i (J i) := by
  let S := fun i ↦ (Finset.range (⌊(r₁ i)⁻¹⌋₊+1)).filter (P i)
  have v (n : ℕ) : ∀ᶠ i in l, n ∈ S i := by
    have g := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨h,Eventually.of_forall p⟩)
    filter_upwards [g.eventually (eventually_ge_atTop (n:ℝ)),e n] with i a b
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor a)),b⟩
  let J := fun i ↦ if w : (S i).Nonempty then (S i).max' w else 0
  refine ⟨J,tendsto_atTop.mpr ?_,?_⟩
  · intro n
    filter_upwards [v n] with i m
    rw [show J i = _ from dite_eq_left (show (S i).Nonempty from ⟨n,m⟩)]
    exact Finset.le_max' _ _ m
  filter_upwards [v 0] with i m
  have u : (S i).Nonempty := ⟨0,m⟩
  rw [show J i = _ from dite_eq_left u]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ u)).2

public theorem blocked_contact (L : Ultrafilter ι) (s : InfiniteReturns c)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (h : Blocked (L:Filter ι) c κ₀ U₁ z)
    (p : 0 < δ) (m : ∀ᶠ i in (L:Filter ι), Room c (κ₀ i) (fun _ _ ↦ True) z δ) :
    contact (L:Filter ι) c κ₀ (fun _ _ ↦ True) (δ/8) z := by
  have E (n : ℕ) : ∀ᶠ i in (L:Filter ι),
      ¬Good c (κ₀ i) (fun _ _ ↦ True) z (resolution n) := by
    filter_upwards [h _ _ (resolution_pos n) (resolution_pos n)] with i v H
    exact v (fun x a j b d _ ↦ H x a j b trivial d)
  obtain ⟨J,g,a⟩ := diagonal_choice E q (fun i ↦ norm_pos_iff.mpr (s.no_center _))
  obtain ⟨w,_,_,f,r⟩ := radius (x:=z) (V₁:=fun _ ↦ z) (t:=0)
    L s p (resolution_lim.comp g) (fun _ ↦ resolution_pos _) tendsto_const_nhds
    ((m.and a).mono fun _ b ↦ ⟨z,mem_sphere.mpr (dist_self _),b⟩)
  rwa [dist_eq_zero.mp f] at r

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
