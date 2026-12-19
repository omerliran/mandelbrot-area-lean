module

public import MandelbrotArea.RimReturnPlaneTaylorCollision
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
# Counting all visits near a marked value at a bounded moment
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
@[expose] public def floor (δ K T : ℝ) (N : ℕ) :=
  min δ ((1/T)^(N+1)/K)

public lemma floor_pos (u : 0 < δ) (k₀ : 1 ≤ K) (t : 1 ≤ T) (N : ℕ) :
    0 < floor δ K T N := by
  have v := one_pos.trans_le k₀
  have w := one_pos.trans_le t
  unfold floor
  exact lt_min u (by positivity)

public lemma lower (s : InfiniteReturns c) (d : δ ≤ ‖dyn c (k+1)‖)
    (e : High.energy c k (N+1) ≤ K) (k₀ : 1 ≤ K) (t : 1 ≤ T)
    (l : i ≤ k) (m : ‖point c k i‖ ≤ T) :
    floor δ K T N ≤ ‖dyn c (i+1)‖ := by
  rcases l.eq_or_lt with rfl|l
  · exact (min_le_left _ _).trans d
  have p := norm_pos_iff.mpr (s.no_center k)
  have q := norm_pos_iff.mpr (s.no_center i)
  have b := norm_pos_iff.mpr (s.nonzero (i+1))
  have a := one_pos.trans_le t
  rw [point,norm_div,div_le_iff₀ p] at m
  have j : 1/T ≤ ‖critical k c‖/‖critical i c‖ := by
    rw [div_le_div_iff₀ a q]
    linarith only [m]
  have w := (High.single l c (N+1)).trans e
  rw [High.atom,div_le_iff₀ b] at w
  exact (min_le_right _ _).trans ((div_le_iff₀' (one_pos.trans_le k₀)).mpr
    ((pow_le_pow_left₀ (by positivity) j (N+1)).trans w))

@[expose] public def visits (c : ℂ) (k j : ℕ) (x : ℂ) (d : ℝ) :=
  (Finset.range (j+1)).filter (fun i ↦ dist (point c k i) x ≤ d)

public lemma mem_visits :
    i ∈ visits c k j x d ↔ i ≤ j ∧ dist (point c k i) x ≤ d := by
  simp only [visits,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

public lemma post_size (m : i ∈ visits c k j x d) (g : ‖x‖ ≤ T) (q : d ≤ 1) :
    ‖point c k i‖ ≤ T+1 := by
  have p := (mem_visits.mp m).2
  rw [dist_eq_norm] at p
  linarith only [norm_sub_norm_le (point c k i) x,g,p,q]

public theorem count (b : 1 ≤ B) (t : 1 ≤ T) (u : 0 < δ) (N : ℕ) (k₀ : 1 ≤ K) :
    ∃ J : ℕ, ∀ {c x : ℂ} {k j : ℕ}, InfiniteReturns c → Shielded c k B →
    δ ≤ ‖dyn c (k+1)‖ → High.energy c k (N+1) ≤ K → ‖x‖ ≤ T → j ≤ k →
    (visits c k j x 1).card ≤ J := by
  have w : 1 ≤ T+1 := by linarith
  obtain ⟨J,U⟩ := Sweep.count b w (floor_pos u k₀ w N)
  refine ⟨J,?_⟩
  intro c x k j s h d e l m
  apply U s h
  intro i y
  have z := post_size y l le_rfl
  have k₁ := (mem_visits.mp y).1.trans m
  refine ⟨k₁,?_,lower s d e k₀ w k₁ z⟩
  rwa [point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center k))] at z

public lemma first_two {I : Finset ℕ} (x : i ∈ I) (y : j ∈ I) (w : i < j) :
    ∃ l ∈ I, ∃ m ∈ I, l < m ∧ ∀ n ∈ I, n < m → n = l := by
  let a : I.Nonempty := ⟨i,x⟩
  let l := I.min' a
  have t : l < j := (Finset.min'_le _ _ x).trans_lt w
  have h : (I.erase l).Nonempty := ⟨j,Finset.mem_erase.mpr ⟨t.ne',y⟩⟩
  let m := (I.erase l).min' h
  have k := Finset.mem_erase.mp (Finset.min'_mem _ h)
  refine ⟨l,Finset.min'_mem _ a,m,k.2,
    lt_of_le_of_ne (Finset.min'_le _ _ k.2) k.1.symm,?_⟩
  intro n p u
  by_contra z
  exact u.not_ge (Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨z,p⟩))

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
