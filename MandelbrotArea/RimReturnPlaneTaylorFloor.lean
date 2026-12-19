module

public import MandelbrotArea.RimReturnPlaneTaylorCluster
public import MandelbrotArea.RimReturnGapPacketFraction
public import MandelbrotArea.SurgeryTerminalPackingRemainder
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
# A terminal derivative lower bound from earlier visits alone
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
namespace Moment
variable {A₀ A₁ : ℝ} {β₀ : ℕ → ℂ} {β₂ : Fin (N+1) → ℂ}
open FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {g₀ g₁ : ℕ → ℂ}
/-- Any lower bound just for earlier visits within twice the terminal
radius suffices to bound the terminal derivative away from zero. -/
public theorem terminal (b : 1 ≤ B) (p : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
    (∀ i < k, ‖critical i c‖ ≤ 2*‖critical k c‖ → η ≤ ‖dyn c (i+1)‖) →
    δ ≤ ‖dyn c (k+1)‖ := by
  let ε := min 1 (η/2)
  have j : 0 < ε := lt_min one_pos (half_pos p)
  obtain ⟨δ,t,H⟩ := Sweep.Packet.shielded 2 b (le_refl 1) j
  refine ⟨δ,t,?_⟩
  intro c k s h m
  by_contra! d
  obtain ⟨i,_,e,a,v,_⟩ := H s h le_rfl d.le (by rw [one_mul])
  have g : ‖critical i c‖ ≤ 2*‖critical k c‖ := by
    rw [dist_eq_norm] at v
    linarith only [norm_sub_norm_le (critical i c) (critical k c),v,
      mul_le_mul_of_nonneg_right (show ε ≤ 1 from min_le_left _ _) (norm_nonneg (critical k c))]
  have E := m i (by omega) g
  exact (half_lt_self p).not_ge (E.trans (a.trans (min_le_right _ _)))

public theorem power_floor {ω : ℝ} (b : 1 ≤ B) (k₀ : 1 ≤ K) (u : 0 ≤ ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
      VariableDisk.Slope c k K ω → δ ≤ ‖dyn c (k+1)‖ := by
  have y := one_pos.trans_le k₀
  let A := K * Real.exp (ω*Real.log 2)
  have a : 0 < A := mul_pos y (Real.exp_pos _)
  obtain ⟨δ,d,Q⟩ := terminal b (one_div_pos.mpr a)
  refine ⟨δ,d,?_⟩
  intro c k s h g
  apply Q s h
  intro i l q
  have v : Prefix.stretch c k i ≤ Real.log 2 := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2),Timing.radial s.exceptional_mem.2,
      div_le_iff₀ (norm_pos_iff.mpr (s.no_center k))]
    exact q
  have e : ‖dyn c (i+1)‖⁻¹ ≤ A :=
    (g i l).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left v u)) y.le)
  rw [one_div]
  exact inv_le_comm₀ a (norm_pos_iff.mpr (s.nonzero _)) |>.mpr e

public theorem power_energy {ω : ℝ} (b : 1 ≤ B) (k₀ : 1 ≤ K) (u : 0 ≤ ω)
    (l : 4+3*ω < (N:ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
      VariableDisk.Slope c k K ω → High.energy c k N ≤ C := by
  obtain ⟨δ,d,J⟩ := power_floor b k₀ u
  obtain ⟨C,_,U⟩ := TerminalPacking.shielded_energy b d k₀ u l
  exact ⟨max 1 C,le_max_left _ _,fun s h g ↦ (U s h (J s h g) g).trans (le_max_right _ _)⟩

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
