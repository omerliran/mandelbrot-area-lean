module

public import MandelbrotArea.RimReturnPlaneDuoUnstable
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
# Instability survives limits of the centered return maps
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
namespace Duo
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

/-- The limit has no neighborhood basis of forward-stable sets at zero. -/
@[expose] public def Unstable (G : ℂ → ℂ) :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ d : ℝ, 0 < d → ∃ y : ℂ, ∃ m : ℕ, ‖y‖ < d ∧ ρ ≤ ‖G^[m] y‖

public theorem limit_exit (L : Ultrafilter ι) (a : 0 < R) (p : 0 < ρ)
    (g : ∀ z : ℂ, ‖z‖ < R → Regular (L:Filter ι) Y G z)
    (f : ∀ d : ℝ, 0 < d → ∃ N : ℕ, ∀ᶠ i in (L:Filter ι),
      ∃ y : ℂ, ∃ m ≤ N, ‖y‖ < d ∧ ρ < ‖(Y i)^[m] y‖) :
    Unstable G := by
  refine ⟨min ρ R,lt_min p a,?_⟩
  intro d q
  by_contra! w
  obtain ⟨N,H⟩ := f _ (half_pos q)
  let P := fun (i : ι) (y : ℂ) ↦ ∃ m ≤ N, ‖y‖ < d/2 ∧ ρ < ‖(Y i)^[m] y‖
  have W (i : ι) : ∃ y : ℂ, ‖y‖ ≤ d/2 ∧ ((∃ z, P i z) → P i y) := by
    by_cases h : ∃ z, P i z
    · obtain ⟨z,m,u,v,r⟩ := h
      exact ⟨z,v.le,fun _ ↦ ⟨m,u,v,r⟩⟩
    exact ⟨0,by rw [norm_zero];exact (half_pos q).le,fun e ↦ (h e).elim⟩
  choose y h u using W
  obtain ⟨z,v⟩ := Univalent.cluster L y h
  have D : ‖z‖ < d := (le_of_tendsto v.norm (Eventually.of_forall h)).trans_lt (half_lt_self q)
  have P₁ (m : ℕ) : ‖G^[m] z‖ < min ρ R := w z m D
  have E (m : ℕ) : Tendsto (fun i ↦ (Y i)^[m] (y i)) (L:Filter ι) (𝓝 (G^[m] z)) := by
    induction m with
    | zero => exact v
    | succ m ih =>
      simp only [iterate_succ_apply']
      exact (g _ ((P₁ m).trans_le (min_le_right _ _))).comp tendsto_id ih
  have X : ∀ᶠ i in (L:Filter ι), ∀ m ∈ Iic N, ‖(Y i)^[m] (y i)‖ < ρ :=
    (eventually_all_finite (finite_Iic N)).mpr fun m _ ↦
      (E m).norm.eventually (gt_mem_nhds ((P₁ m).trans_le (min_le_left _ _)))
  obtain ⟨i,j,k⟩ := (H.and X).exists
  obtain ⟨m,b,_,t⟩ := u i j
  exact t.not_ge (k m b).le

variable {σ₀ : ι → ℕ}

public theorem limit_unstable (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (a : 0 < R)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (ν₀ v) (σ₀ v) T η ε)
    (g : ∀ z : ℂ, ‖z‖ < R → Regular (L:Filter ι)
      (fun v ↦ lagMap c (κ₀ v) (ν₀ v) (σ₀ v)) G z) :
    Unstable G := by
  obtain ⟨ρ,o,H⟩ := instability b t e
  apply limit_exit L a o g
  intro d p
  obtain ⟨u,N,q,F⟩ := H d p
  refine ⟨N,?_⟩
  filter_upwards [h u q] with i U
  exact F s U.1 U.2 q le_rfl

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
