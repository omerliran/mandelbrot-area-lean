module

public import MandelbrotArea.RimReturnPlaneSurvivorDelay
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
# A bounded derivative or arbitrarily many matching return gaps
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

open Duo Delivery
variable {σ₀ : ι → ℕ}

/-- A nonempty graph of critical visit times with more than N neighbors
at every vertex. The matching gaps are measured about the endpoint. -/
@[expose] public def crowded (c y z : ℂ) (n : ℕ) (R : ℝ) (N : ℕ) :=
  ∃ I ⊆ times c y n R, I.Nonempty ∧
    ∀ i ∈ I, N < (neighbors (matched c y z n R) I i).card

public lemma crowded_of (q : ¬sparse (matched c y z n R) (times c y n R) N) :
    crowded c y z n R N := by
  unfold sparse at q
  push Not at q
  exact q

/-- At each frontier point in the clear set the same radius works for
all test scales, all compact avoidance targets, and all degrees N. -/
public theorem PathBarrier.dichotomy (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Fine (L:Filter ι) c κ₀ B T η)
    (f : PathBarrier (L:Filter ι) c κ₀ σ₀ α S W) (a : 0 < α)
    (g : o ∈ Reach.clear (L:Filter ι) c κ₀) (j : o ∈ frontier W) :
    ∃ r : ℝ, 0 < r ∧ ∀ U ⊆ W, IsCompact U → ∀ ρ : ℝ, 0 < ρ → ∀ N : ℕ,
      ∀ᶠ v in (L:Filter ι), ∃ z : ℂ, ∃ n : ℕ,
        returning c (κ₀ v) (σ₀ v) α o ρ U z n ∧
        let R := ‖critical (κ₀ v) c‖*r
        let y := (quad c)^[n] z
        (‖deriv ((quad c)^[n]) z‖ < 10^20 ∧ ∃ G, Lift c G y n (250*R) ∧ G y = z) ∨
        (crowded c y z n R N ∧ ¬∃ G, Lift c G y n (250*R) ∧ G y = z) := by
  obtain ⟨r,p,G⟩ := sparse_inverse s b t e h g
  refine ⟨r,p,?_⟩
  intro U u k ρ q N
  have A := f.backtrack L s a g j u k (lt_min q p) (by positivity : 0 < 250*r)
  filter_upwards [A,G _ (Real.sqrt_pos_of_pos a) N] with v D J
  obtain ⟨z,n,H,F⟩ := D
  rw [show ‖critical (κ₀ v) c‖*(250*r)=250*(‖critical (κ₀ v) c‖*r) by ring] at F
  obtain ⟨z₀,n₀,y₀,c₀,a₀,b₀⟩ := H
  have p₀ := norm_nonneg (critical (κ₀ v) c)
  have I := closedBall_subset_closedBall (x:=critical (κ₀ v) c*o)
    (mul_le_mul_of_nonneg_left (min_le_left ρ r) p₀)
  have P := J z n n₀ (closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (min_le_right _ _) p₀) y₀) b₀
  refine ⟨z,n,⟨I z₀,n₀,I y₀,c₀,a₀,b₀⟩,?_⟩
  by_cases V : ∃ G, Lift c G ((quad c)^[n] z) n (250*(‖critical (κ₀ v) c‖*r)) ∧
      G ((quad c)^[n] z) = z
  · exact Or.inl ⟨lt_of_not_ge fun x ↦ F ⟨x,V⟩,V⟩
  exact Or.inr ⟨crowded_of (mt P V),V⟩

/-- The earliest vertex already yields more than N distinct positive
matching lags from a single critical visit. -/
public theorem crowded.many_lags (h : crowded c y z n R N) :
    ∃ i < n, critical i c ∈ ball y (1024*R) ∧
      ∃ J : Finset ℕ, N < J.card ∧ ∀ d ∈ J, 0 < d ∧ i+d < n ∧
        critical (i+d) c ∈ ball y (1024*R) ∧ matched c y z n R d := by
  obtain ⟨I,v,b,H⟩ := h
  let i := I.min' b
  have p : i ∈ I := I.min'_mem _
  let K := neighbors (matched c y z n R) I i
  have q (j) (a : j ∈ K) : i < j :=
    lt_of_le_of_ne (I.min'_le j (Finset.mem_filter.mp a).1) (Finset.mem_filter.mp a).2.1
  have f : InjOn (fun j ↦ j-i) K := by
    intro j m l t e
    change j-i = l-i at e
    have := q j m
    have := q l t
    omega
  obtain ⟨m,l⟩ := Finset.mem_filter.mp (v p)
  refine ⟨i,Finset.mem_range.mp m,l,K.image (fun j ↦ j-i),?_,?_⟩
  · rw [Finset.card_image_of_injOn f]
    exact H _ p
  intro d a
  obtain ⟨j,j₀,rfl⟩ := Finset.mem_image.mp a
  have t := q j j₀
  obtain ⟨j₁,_,g⟩ := Finset.mem_filter.mp j₀
  obtain ⟨l,m⟩ := Finset.mem_filter.mp (v j₁)
  rw [Nat.sub_eq_zero_of_le t.le,zero_add] at g
  rw [Nat.add_sub_of_le t.le]
  exact ⟨Nat.sub_pos_of_lt t,Finset.mem_range.mp l,m,g⟩

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
