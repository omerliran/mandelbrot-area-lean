module

public import MandelbrotArea.RimReturnPlaneLagRoots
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
# A uniform count at expanding revisits and finite power tests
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

/-- Uniform converse to the expansion test. No margin in time or
separation from other visits is required. -/
public theorem expanding_count (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (r : 1 < A) :
    ∃ δ : ℝ, ∃ N : ℕ, 0 < δ ∧ ∀ ⦃k i j : ℕ⦄, Shielded c k B →
      Revisit c k i j T η δ → A*‖dyn c i‖ ≤ ‖dyn c j‖ →
      (Moment.visits c k k (Moment.point c k i) δ).card ≤ N := by
  by_contra! U
  let d := fun n : ℕ ↦ (1:ℝ)/(n+1:ℝ)
  let L := Ultrafilter.of (atTop:Filter ℕ)
  have q : Tendsto d (L:Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose k i j h z V W using fun n ↦ U (d n) n (by unfold d; positivity)
  have H (ε : ℝ) (y : 0 < ε) : ∀ᶠ n in (L:Filter ℕ), Shielded c (k n) B ∧
      Revisit c (k n) (i n) (j n) T η ε :=
    (q.eventually (ge_mem_nhds y)).mono fun n w ↦ ⟨h n,(z n).relax w⟩
  obtain ⟨a,_,v,_⟩ := slope_limit L s b t e H
  have J : A ≤ ‖a‖ := by
    apply ge_of_tendsto' v.norm
    intro n
    rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr (s.nonzero _))]
    exact V n
  obtain ⟨R,N,p,F⟩ := (count_iff s b t e H v).mp (r.trans_le J)
  obtain ⟨n,Z,Y,l⟩ := (F.and ((q.eventually (ge_mem_nhds p)).and
    ((eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)))).exists
  apply (W n).not_ge
  refine le_trans (Finset.card_le_card ?_) (Z.trans l)
  intro x u
  obtain ⟨u₀,g⟩ := mem_visits.mp u
  exact mem_visits.mpr ⟨u₀,g.trans Y⟩

/-- For a tolerance depending arbitrarily on the exponent, every nearly neutral pair has a
bounded positive power whose multiplier is close to one. -/
public theorem power_test (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (E : ℕ → ℝ) (p : ∀ m, 0 < E m) :
    ∃ δ : ℝ, ∃ N : ℕ, 0 < δ ∧ ∀ ⦃k i j : ℕ⦄, Shielded c k B →
      Revisit c k i j T η δ → ‖dyn c j‖ ≤ (1+δ)*‖dyn c i‖ →
      ∃ m ≤ N, 0 < m ∧ dist ((dyn c j/dyn c i)^m) 1 < E m := by
  by_contra! U
  let d := fun n : ℕ ↦ (1:ℝ)/(n+1:ℝ)
  let L := Ultrafilter.of (atTop:Filter ℕ)
  have q : Tendsto d (L:Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose k i j h z V W using fun n ↦ U (d n) n (by unfold d; positivity)
  have H (ε : ℝ) (y : 0 < ε) : ∀ᶠ n in (L:Filter ℕ), Shielded c (k n) B ∧
      Revisit c (k n) (i n) (j n) T η ε :=
    (q.eventually (ge_mem_nhds y)).mono fun n w ↦ ⟨h n,(z n).relax w⟩
  obtain ⟨a,l,v,_⟩ := slope_limit L s b t e H
  have Q := q.const_add 1
  rw [add_zero] at Q
  have J : ‖a‖ ≤ 1 := by
    apply le_of_tendsto_of_tendsto' v.norm Q
    intro n
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.nonzero _))]
    exact V n
  obtain ⟨m,u,G⟩ := neutral s b t e H v (le_antisymm J l)
  have R := v.pow m
  rw [G] at R
  obtain ⟨n,Y,j₀⟩ := ((Metric.tendsto_nhds.mp R (E m) (p m)).and
    ((eventually_ge_atTop m).filter_mono (Ultrafilter.of_le _))).exists
  exact Y.not_ge (W n m j₀ u)

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
