module

public import MandelbrotArea.RimReturnPlaneLagShort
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
# Incompatibility of two short returns in one chart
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
open Continuation Duo
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

open Sweep.NearlyNeutral
variable {l₀ b₁ l₁ : ℕ}

/-- An infinite-order derivative at the strong return is incompatible
with any sufficiently close short return of multiplier near one. -/
public theorem incompatible (t : 1 ≤ T) (g : 0 < η) (p : 0 < α) (o : α ≤ 1)
    (v : a ≠ 0) (f : ∀ n : ℕ, 0 < n → a^n ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x y : ℂ} {k n q j : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → 0 < n → n ≤ k → 0 < q → n+q ≤ k+1 →
      dist (critical n c) c ≤ T*L^2 → dist (critical (n+q) c) c ≤ T*L^2 →
      η ≤ ‖dyn c n‖ → dist (critical (n+q) c) (critical n c) ≤ δ*L^2 →
      dist (mulAt c (critical n c) q) a ≤ δ →
      0 < j → j ≤ k+1 → (quad c)^[j] x = y →
      Backward.Inverse c y x j (α*L^2) →
      dist x (critical n c) ≤ δ*L^2 → dist y (critical n c) ≤ δ*L^2 →
      dist (mulAt c x j) 1 ≤ δ → False := by
  let R := min (α/16) (η/256)
  have P : 0 < R := by unfold R; positivity
  have M : R ≤ α/16 := min_le_left ..
  have U : 16*R ≤ 1 := by linarith only [M,o]
  obtain ⟨σ,b,W⟩ := Sweep.no_disk t (show 0 < 16*R by positivity) U
  obtain ⟨D,r,H⟩ := nonresonant P b (5*T) v f
  let δ := min D R
  have e : δ ≤ R := min_le_right ..
  have l : δ ≤ D := min_le_left ..
  have h : δ ≤ 1 := by linarith only [e,U]
  refine ⟨δ,lt_min r P,?_⟩
  intro c x y k n q j L B s n₀ n₁ j₀ j₁ X Y E A Q u d F J I K Z
  have a₀ := B.pos
  have B₀ := sq_pos_of_pos a₀
  have S : L^2 ≤ dist (critical n c) c := by
    rw [← Nat.sub_add_cancel n₀,square_distance]
    exact pow_le_pow_left₀ a₀.le (B.earlier _ (by omega)) 2
  obtain ⟨z,C,N⟩ := zoom_test a₀ (W B s u d S X)
  have V : ‖mulAt c x j‖ ≤ 2 := by
    rw [dist_eq_norm] at Z
    linarith only [Z,h,norm_sub_norm_le (mulAt c x j) 1,norm_one (α:=ℂ)]
  let w := (x-critical n c)/((L^2:ℝ):ℂ)
  have O := zoom_scale B₀ (critical n c) x
  have L₀ := zoom_point B₀ j _ x c w O.1
  have L₁ := zoom_point B₀ q (critical n c) (critical n c) c 0 (by simp)
  have Q₀ : (quad c)^[q] (critical n c) = critical (n+q) c := by
    rw [critical_eq,← iterate_add_apply,critical_eq,Nat.add_comm]
  refine H (zoom_entire c (critical n c) j (L^2)) (zoom_entire c (critical n c) q (L^2))
    (fun _ m ↦ (short_bound a₀ o J V (I.trans (mul_le_mul_of_nonneg_right
      (e.trans M) B₀.le)) (K.trans (mul_le_of_le_one_left B₀.le h)) M m).trans
        (by linarith only [t])) (fun _ m ↦ strong_bound B n₁ j₀ j₁ X Y E (min_le_right ..) m)
    (zoom_pair B₀ c (critical n c) q j) (z:=z) (by linarith only [C]) N (w:=w) ?_ ?_ ?_ ?_ ?_
  · rw [show w = _ from rfl,O.2]
    exact ((div_le_iff₀ B₀).mpr I).trans l
  · rw [L₀.1,F]
    exact ((div_le_iff₀ B₀).mpr K).trans l
  · rw [L₀.2]; exact Z.trans l
  · rw [L₁.1,Q₀]; exact ((div_le_iff₀ B₀).mpr A).trans l
  rw [L₁.2]; exact Q.trans l

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
