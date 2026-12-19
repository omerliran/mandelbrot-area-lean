module

public import MandelbrotArea.RimReturnPlaneFlightOpen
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
# A single interior visit controls the number and strength of nearby passes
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
variable {β₀ : ℕ → ℂ}


public lemma square_close (s : InfiniteReturns c) (q : R ≤ 1)
    (v : ‖Moment.point c k i‖ ≤ T) (w : n ∈ Moment.visits c k j (Moment.point c k i) R) :
    dist (critical (n+1) c) (critical (i+1) c) ≤ R*(2*T+1)*‖critical k c‖^2 := by
  have p := norm_pos_iff.mpr (s.no_center k)
  have d := (mem_visits.mp w).2
  have a := post_size w v q
  rw [dist_eq_norm,Moment.point,Moment.point,← sub_div,norm_div,div_le_iff₀ p] at d
  rw [Moment.point,norm_div,div_le_iff₀ p] at a v
  rw [critical,critical,dist_eq_norm,add_sub_add_right_eq_sub,sq_sub_sq,norm_mul]
  have h : ‖critical n c + critical i c‖ ≤ (2*T+1)*‖critical k c‖ := by
    exact (norm_add_le _ _).trans (by linarith only [a,v])
  calc
    _ ≤ ((2*T+1)*‖critical k c‖)*(R*‖critical k c‖) :=
      mul_le_mul h d (norm_nonneg _) ((norm_nonneg _).trans h)
    _ = _ := by ring

public theorem local_count (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (u : ℕ) :
    ∃ R θ : ℝ, ∃ N : ℕ, 0 < R ∧ 0 < θ ∧
    ∀ {c : ℂ} {k i j : ℕ}, InfiniteReturns c → Shielded c k B → j ≤ k →
      FlightInterior.Interior k (i+1) u → η ≤ ‖dyn c (i+1)‖ → ‖Moment.point c k i‖ ≤ T →
      (Moment.visits c k j (Moment.point c k i) R).card ≤ N ∧
        ∀ l ∈ Moment.visits c k j (Moment.point c k i) R, θ < ‖dyn c (l+1)‖ := by
  obtain ⟨A,g,F⟩ := FlightWindow.source b
  obtain ⟨α,p,H⟩ := FlightInterior.finite b t g e
  obtain ⟨θ,N,z,G⟩ := H u
  let R := min 1 (α/(2*T+2))
  have r : 0 < R := by unfold R; positivity
  have q : R ≤ 1 := min_le_left _ _
  have a : R*(2*T+1) < α := by
    have a₀ : R ≤ α/(2*T+2) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*T+2)).mp a₀,r]
  refine ⟨R,θ,N,r,z,?_⟩
  intro c k i j s h l H₀ v w
  have Ω := F s h (norm_nonneg _)
  apply G Ω H₀ v (by rwa [Moment.point,norm_div,div_le_iff₀ Ω.pos] at w)
  intro n y
  exact ⟨(mem_visits.mp y).1.trans l,
    (square_close s q w y).trans_lt (mul_lt_mul_of_pos_right a (pow_pos Ω.pos 2))⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
