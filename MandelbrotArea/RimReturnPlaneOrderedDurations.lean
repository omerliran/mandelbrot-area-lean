module

public import MandelbrotArea.RimReturnPlaneOrderedPositions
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
# A uniform bound on safe inverse durations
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

/-- A finite set of approximations on the half disk, uniform over
all members of the bounded family. -/
public lemma chart_net (K : ℝ) (p : 0 < ε) :
    ∃ J : Finset (ℂ → ℂ), ∀ G, Family G K → ∃ F ∈ J, Close F G ε := by
  by_contra! h
  choose Y a b using h
  let L := Ultrafilter.of (atTop : Filter (Finset (ℂ → ℂ)))
  obtain ⟨G,_,_,m⟩ := family_limit L a
  obtain ⟨j,r,q⟩ := ((m ε p).and ((eventually_ge_atTop ({G} : Finset (ℂ → ℂ))).filter_mono
    (Ultrafilter.of_le _))).exists
  exact b j G (q (Finset.mem_singleton_self _)) r

/-- Outside the reversible region, only a bounded number of distinct
durations can support safe charts on fixed disks. -/
public theorem duration_bound (L : Ultrafilter ι) (s : InfiniteReturns c)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (h : o ∉ reversible (L:Filter ι) c κ₀)
    (p : 0 < d) (a : 0 < A) :
    ∃ M : ℕ, ∀ᶠ i in (L:Filter ι), ∀ n : ℕ, 0 < n →
      ¬∀ j : ℕ, j ≤ M → ∃ F, Safe c (critical (κ₀ i) c) o d (size o d) A ((j+1)*n) F := by
  obtain ⟨ε,b,T⟩ := local_separate L s q h p a (K:=size o d) (by unfold size; positivity)
  obtain ⟨J,j⟩ := chart_net (size o d) (half_pos b)
  refine ⟨J.card,?_⟩
  filter_upwards [T] with i X n v t
  have H (k : Fin (J.card+1)) :
      ∃ G : ↑J, ∃ F, Safe c (critical (κ₀ i) c) o d (size o d) A ((k.val+1)*n) F ∧
        Close G.val F (ε/2) := by
    obtain ⟨F,m⟩ := t k.val (Nat.le_of_lt_succ k.isLt)
    obtain ⟨G,r,y⟩ := j F m.family
    exact ⟨⟨G,r⟩,F,m,y⟩
  choose G F V U using H
  obtain ⟨k,l,m,r⟩ := Fintype.exists_ne_map_eq_of_card_lt G (by simp)
  have w := U k
  rw [r] at w
  have e := Nat.mul_right_cancel v (X (V k) (V l)
    ((w.symm.trans (U l)).increase (by linarith))).1
  exact m (Fin.ext (Nat.succ.inj e))

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
