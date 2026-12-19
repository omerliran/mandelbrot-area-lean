module

public import MandelbrotArea.RimReturnPlaneSurvivorColor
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
# A uniform inverse radius in the presence of many matching gaps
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


open Duo

/-- The same radius works for every fixed bound on degeneracy of the
graph of matching gaps. No bound is imposed on the number of vertices. -/
public theorem sparse_inverse [l.NeBot] (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (h : Fine l c κ₀ B T η)
    (g : o ∈ Reach.clear l c κ₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ α : ℝ, 0 < α → ∀ N : ℕ, ∀ᶠ v in l,
      ∀ z : ℂ, ∀ n : ℕ, 0 < n →
        let u := critical (κ₀ v) c
        let y := (quad c)^[n] z
        y ∈ closedBall (u*o) (‖u‖*r) →
        (∀ i < n, α*‖u‖ ≤ ‖(quad c)^[i] z‖) →
        sparse (matched c y z n (‖u‖*r)) (times c y n (‖u‖*r)) N →
        ∃ G, Lift c G y n (250*(‖u‖*r)) ∧ G y = z := by
  obtain ⟨ρ,p,F⟩ := h.after s b t e g
  obtain ⟨R,d,H⟩ := g
  let r := min R ρ/1025
  have P : 0 < r := by unfold r;positivity
  have E : 1025*r = min R ρ := by unfold r; ring
  have q : 1025*r ≤ ‖o‖ := E.le.trans ((min_le_left _ _).trans H.exists.choose_spec.1)
  refine ⟨r,P,?_⟩
  intro α a N
  let ε : ℝ := 1/(10^25*((N:ℝ)+1))
  let C := max (10^103) (stretch (1-ε^2)+1)
  have b₀ : 10^103 ≤ C := le_max_left _ _
  have u₀ : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^103) b₀
  have a₀ : 0 < ε := by unfold ε; positivity
  have h₀ : ε ≤ 1/4 := by
    unfold ε
    rw [div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α:=ℝ) N]
  have b₁ : ((N:ℝ)+1)*(10^23*ε) ≤ 1/100 := by
    unfold ε
    field_simp
    norm_num
  filter_upwards [F (C/α^2)] with v f z n n₀ u y m l w
  have S := setup s a b₀ q (E.le.trans (min_le_right _ _)) f rfl m l
  apply S.of_total (mul_pos (norm_pos_iff.mpr (s.no_center _)) P) n₀
  intro b t
  exact (t.painted S w a₀ h₀ (fun i d ↦
    priced a u₀ (le_max_right _ _) (norm_nonneg _) (l i d))).trans b₁

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
