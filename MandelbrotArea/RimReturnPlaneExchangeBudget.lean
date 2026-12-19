module

public import MandelbrotArea.RimReturnPlaneExchangeRoutes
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
# One transfer error for all the returning branches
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
public theorem pooled (e : ‖c‖ ≤ 2) (b : Budget c 0 F X)
    (m : MeasurableSet U) (d : U ⊆ ball (0:ℂ) 4) (v : V ⊆ U)
    (q : IsOpen A₁) (p : IsOpen A₂)
    (f : volume A₁ ≠ ⊤) (u : volume.real A₁ = volume.real A₂) (t : 0 < volume.real A₁)
    (a₁ : A₁ ⊆ V) (a₂ : A₂ ⊆ V) :
    10000*(∫ z in pool c F U V A₁, ‖F z‖) ≤
      10001*((∫ z in A₂, ‖F z‖) + X) := by
  have i := b.integrable.mono_set d
  have s := (Routes.total q a₁ c i).const_mul 10000
  have l := (Routes.total p a₂ c i).const_mul 10001
  apply (le_of_tendsto_of_tendsto s l (Eventually.of_forall fun J ↦ ?_)).trans
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (reverse e b m d p.measurableSet (a₂.trans v))
    exact setIntegral_mono_set (i.mono_set inter_subset_left).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ h ↦ pool_subset a₂ h)
  dsimp only
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun D _ ↦ (Routes.spec D).1.compare i q.measurableSet
    p.measurableSet f u t a₁ a₂ (Routes.spec D).2.1

/-- W consists of the possible other sources, including the thin rim.
All well extended branches pay just one copy of the reverse error. -/
public theorem compare (e : ‖c‖ ≤ 2) (b : Budget c 0 F X)
    (m : MeasurableSet U) (d : U ⊆ ball (0:ℂ) 4) (v : V ⊆ U)
    (q : IsOpen A₁) (p : IsOpen A₂)
    (f : volume A₁ ≠ ⊤) (u : volume.real A₁ = volume.real A₂) (t : 0 < volume.real A₁)
    (a₁ : A₁ ⊆ V) (a₂ : A₂ ⊆ V)
    (n : MeasurableSet S) (r : S ⊆ ball (0:ℂ) 4) (a : A₁ ⊆ S)
    (j : MeasurableSet W) (w : W ⊆ ball (0:ℂ) 4)
    (h : source c S A₁ ⊆ pool c F U V A₁ ∪ W) :
    10000*(∫ z in A₁, ‖F z‖) ≤ 10001*(∫ z in A₂, ‖F z‖) +
      10000*(∫ z in W, ‖F z‖) + 20001*X := by
  have C := pooled e b m d v q p f u t a₁ a₂
  have Y := Exterior.Sweep.sweep e b n r q.measurableSet a
  have l : pool c F U V A₁ ⊆ ball (0:ℂ) 4 := (pool_subset a₁).trans
    (inter_subset_left.trans d)
  have g : source c S A₁ ⊆ (pool c F U V A₁ \ W) ∪ W := by
    intro z i
    rcases h i with j|j
    · by_cases k : z ∈ W
      · exact .inr k
      exact .inl ⟨j,k⟩
    exact .inr j
  have G := Exterior.Sweep.mono b.integrable g
  have H := Exterior.Sweep.mono b.integrable
    (sdiff_subset (s:=pool c F U V A₁) (t:=W))
  rw [Exterior.Sweep.add b.integrable j disjoint_sdiff_left,exact_mass w,
    exact_mass (show source c S A₁ ⊆ ball 0 4 from inter_subset_left.trans r)] at G
  rw [exact_mass l] at H
  linarith only [C,Y,G,H]

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
