module

public import MandelbrotArea.RimReturnPlaneOrderedFrequency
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
# Critical orbit positions on individual excursions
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
open Continuation

/-- Excursions on the critical orbit with arbitrarily many visits.
The central clearance here can shrink as d decreases. -/
@[expose] public def repeated (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (o : ℂ) :=
  ∀ d : ℝ, 0 < d → ∃ α : ℝ, 0 < α ∧ ∀ M : ℕ, ∀ᶠ i in l,
    let u := critical (κ₀ i) c
    ∃ j n : ℕ, Avoid c u (critical j c) n α ∧ M < (hits c u o (critical j c) d n).card

public lemma actual_excursion (h : N < (actual c u o d α j).card) :
    ∃ i n : ℕ, Avoid c u (critical i c) n α ∧ N < (hits c u o (critical i c) d n).card := by
  let I := actual c u o d α j
  have q : I.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
  let i := I.min' q
  obtain ⟨_,_,_,_,F⟩ := Finset.mem_filter.mp (I.min'_mem q)
  refine ⟨i,j-i,?_,lt_of_lt_of_le h ?_⟩
  · intro t p
    rw [critical_eq,← iterate_add_apply,← critical_eq]
    exact F _ (by omega : i ≤ t+i) (by omega)
  apply Finset.card_le_card_of_injOn (fun k ↦ k-i)
  · intro k w
    have s : i ≤ k := I.min'_le _ w
    obtain ⟨a,b,_⟩ := Finset.mem_filter.mp w
    have r := Finset.mem_range.mp a
    change k-i ∈ hits _ _ _ _ _ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
    rwa [critical_eq,← iterate_add_apply,Nat.sub_add_cancel s,← critical_eq]
  intro j₀ v k₀ w y
  have s : i ≤ j₀ := I.min'_le _ v
  have t : i ≤ k₀ := I.min'_le _ w
  change j₀-i = k₀-i at y
  omega

public theorem forced_visits (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Duo.Fine (L:Filter ι) c κ₀ B T η)
    (g : o ∈ failures (L:Filter ι) c κ₀) : repeated (L:Filter ι) c κ₀ o := by
  intro d p
  obtain ⟨α,a,H⟩ := nearby L s b t e h g (half_pos p)
  refine ⟨α/2,half_pos a,?_⟩
  intro M
  filter_upwards [H (M+1)] with i y
  obtain ⟨j,_,J⟩ := (y o (mem_ball_self (half_pos (half_pos p)))).actual_count s (s.no_center _)
  rw [show 2*(d/2)=d by ring] at J
  exact actual_excursion J

/-- It suffices to test continua where the critical orbit has
arbitrarily frequent visits to every disk on a single excursion.
The return test involves neither derivative nor inverse conditions. -/
public theorem position_coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Trial c B T R N ε (κ₀ i))
    (h : ∀ S ⊆ Reach.clear (L:Filter ι) c κ₀, IsCompact S → IsConnected S →
      S.Nontrivial → (∀ o ∈ S, repeated (L:Filter ι) c κ₀ o) →
      ¬{o ∈ S | concentrated (L:Filter ι) c κ₀ o}.Countable) :
    Ample c := by
  by_contra u
  obtain ⟨S,g,k,f,n,E,a,_,D⟩ := constrained L s u b t p w
  obtain ⟨θ,_,_,y,_,_,H⟩ := trial_focus L s b t p w
  have Q : ∀ o ∈ S, repeated (L:Filter ι) c κ₀ o :=
    fun o j ↦ forced_visits L s b (by linarith only [t] : 1 ≤ T+1) y H.fine
      ⟨(g j).1,fun r ↦ (g j).2 (Or.inl r)⟩
  apply h S (g.trans sdiff_subset) k f n Q
  apply a.mono
  rintro o ⟨m,j⟩
  by_contra z
  exact j.excludes (D o ⟨m,z⟩)

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
