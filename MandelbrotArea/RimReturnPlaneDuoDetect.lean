module

public import MandelbrotArea.RimReturnPlaneDuoContrast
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
# A triangular estimate for the two sets of poles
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

/-- An earlier prefix contributes no poles at a later isolated first visit. -/
public lemma earlier (s : InfiniteReturns c) (l : i < j)
    (S : Single c k i j σ) (t : d < σ) (h : n ≤ i) :
    AnalyticOnNhd ℂ (Moment.part c k n) (closedBall (Moment.point c k i) d) := by
  rw [show Moment.part c k n = _ from funext (partial_fractions s k n)]
  intro z m
  have v := (mem_closedBall.mp m).trans_lt t
  have q : z ≠ 0 := fun w ↦ by
    rw [w,dist_zero_left] at v
    exact v.not_ge S.1
  apply AnalyticAt.add _ (analyticAt_const.div analyticAt_id q)
  apply Finset.analyticAt_fun_sum
  intro y w
  have u := (Finset.mem_range.mp w).trans_le h
  have P := S.2 y (u.trans l) u.ne
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr fun e ↦ v.not_ge (e.symm ▸ P))

/-- The earlier difference is analytic in the later disk. In the other direction
only the bounded pole contribution inside the first disk must be paid. -/
public lemma cross (Ω : Source c k r ρ A B δ) (l : i < j) (h : n ≤ k) (v : m ≤ k)
    (t : 1 ≤ T) (p : 1 ≤ M) (x : ‖Moment.point c k i‖ ≤ T) (S : Single c k i j σ)
    (q : 0 < η) (u : d < σ) (w : d < R) (e : R ≤ 1)
    (a : (visits c k k (Moment.point c k i) R).card ≤ N)
    (b : ∀ n ∈ visits c k k (Moment.point c k i) R, η ≤ ‖dyn c (n+1)‖) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall (Moment.point c k i) d) ∧
      ∀ z, TestedOn c k M z → ‖difference c k n m z-G z‖ ≤
        if n ≤ i ∧ m ≤ i then 0 else 2*(N*(4096*A/η*(T+1)*M)) := by
  by_cases V : n ≤ i ∧ m ≤ i
  · refine ⟨difference c k n m,
      fun z a ↦ (earlier Ω.returns l S u V.1 z a).sub (earlier Ω.returns l S u V.2 z a),
      fun _ _ ↦ by simp [V]⟩
  have I : visits c k k (Moment.point c k i) d ⊆ visits c k k (Moment.point c k i) R :=
    fun _ v ↦ mem_visits.mpr ⟨(mem_visits.mp v).1,(mem_visits.mp v).2.trans w.le⟩
  have L := (Finset.card_le_card I).trans a
  obtain ⟨F,J₁,B₁⟩ := local_part Ω h t p x (u.trans_le S.1) (w.le.trans e) q L
    (fun _ y ↦ b _ (I y))
  obtain ⟨G,J₂,B₂⟩ := local_part Ω v t p x (u.trans_le S.1) (w.le.trans e) q L
    (fun _ y ↦ b _ (I y))
  refine ⟨fun z ↦ F z-G z,fun z a ↦ (J₁ z a).sub (J₂ z a),?_⟩
  intro z v
  rw [ite_eq_right V,difference,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (B₁ _ v) (B₂ _ v))

public lemma detect_pair (s : InfiniteReturns c) (l : i < j) (S : Single c k i j σ)
    (p : 0 < d) (u : d < σ) (t : d ≤ 1)
    (D : AnalyticOnNhd ℂ G (closedBall (Moment.point c k i) d))
    (H : ∀ z ∈ sphere (Moment.point c k i) d, TestedOn c k M z)
    (E : ∀ z, TestedOn c k M z → ‖difference c k n m z-G z‖ ≤ C)
    (L : ∀ z, TestedOn c k M z →
      ‖difference c k i j z - a*difference c k n m z‖ ≤ X) :
    ‖Moment.charge c k j i‖ ≤ X+‖a‖*C := by
  have Q := Moment.detect_local s l S p u (G:=fun z ↦ a*G z)
    (fun z v ↦ analyticAt_const.mul (D z v)) (A:=X+‖a‖*C) (by
      intro z v
      have b := H _ v
      have e := norm_sub_le_norm_sub_add_norm_sub (difference c k i j z)
        (a*difference c k n m z) (a*G z)
      rw [← mul_sub,norm_mul] at e
      exact e.trans (add_le_add (L z b) (mul_le_mul_of_nonneg_left (E z b) (norm_nonneg _))))
  have a₀ : 0 ≤ X+‖a‖*C := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans Q) p
  exact Q.trans (mul_le_of_le_one_left a₀ t)

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
