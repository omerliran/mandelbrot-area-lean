module

public import MandelbrotArea.RimReturnPlanePolarCluster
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
# Coverage without any test at the isolated excluded positions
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
namespace Polar
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

public theorem Law.incompatible (L : Ultrafilter ι) (a : Law (L:Filter ι) c κ₀ B)
    (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i)) : False := by
  obtain ⟨ε,θ,z,_,y,F⟩ := a.cluster s b t N (lt_min p one_pos) (min_le_right _ _)
  let d := min ε (θ/2)
  have u := lt_min z (half_pos y)
  have D : d < θ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self y)
  obtain ⟨m,⟨_,_,i,j,x,l,r,f,C,I,J,P⟩,V⟩ := ((w _ u).and_eventually F).exists
  let k := κ₀ m
  have E : visits c k j x (min R 1) ⊆ visits c k j x R :=
    fun _ e ↦ mem_visits.mpr ⟨(mem_visits.mp e).1,(mem_visits.mp e).2.trans (min_le_left _ _)⟩
  obtain ⟨i',A,j',B',l',U,Z⟩ := V l r f ((Finset.card_le_card E).trans C)
    (I.trans (min_le_left _ _)) (J.trans (min_le_left _ _))
  have G := P i' (E A) j' (E B') l'
  have e := pos_of_mul_pos_right ((norm_pos_iff.mpr (sub_ne_zero.mpr Z)).trans_le G) u.le
  exact (mul_lt_mul_of_pos_right D e).not_ge (U.trans G)

/-- Local geometry is required only at the nonisolated excluded positions
and at infinity. There is no multiplier or dynamical-derivative condition. -/
public theorem coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i))
    (g : Accumulation (postLimit (L:Filter ι) c κ₀) (Reach.clear (L:Filter ι) c κ₀)) :
    Ample c := by
  by_contra h
  have v := (Ultrafilter.frequently_iff_eventually.mp (w 1 one_pos)).mono fun _ i ↦ i.2.1
  have q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε e
    filter_upwards [Ultrafilter.frequently_iff_eventually.mp (w ε e)] with i H
    simpa only [dist_zero_right,norm_norm] using H.1
  have a : Law (L:Filter ι) c κ₀ B := ⟨v,fun _ m ↦ estimate L s h b v q g m⟩
  exact a.incompatible L s b t p w

public theorem interior_coverage {u : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u ε (κ₀ i))
    (g : Accumulation (postLimit (L:Filter ι) c κ₀) (Reach.clear (L:Filter ι) c κ₀)) :
    Ample c := by
  obtain ⟨d,J,y,F⟩ := InteriorTrial.reduce u s b t e p
  exact coverage L s b t y (N:=J) (fun ε z ↦ (w _ z).mono (fun _ ↦ F)) g

end Polar

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
