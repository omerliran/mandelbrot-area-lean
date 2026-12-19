module

public import MandelbrotArea.RimReturnChartConcentration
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
# A derivative floor on regions with bounded scaled differentials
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
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
public lemma lower_patch (q : ‖x‖ < r) (a : H x ≠ 0)
    (h : Regular l Y H x) :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ s+‖x‖ ≤ r ∧
      ∀ᶠ i in l, ∀ z ∈ ball x s, C ≤ ‖Y i z‖ := by
  obtain ⟨C,c,d⟩ := exists_between (norm_pos_iff.mpr a)
  unfold Regular at h
  obtain ⟨P,p,Q,f,e⟩ := eventually_prod_iff.mp (h.norm.eventually (lt_mem_nhds d))
  obtain ⟨t,j,w⟩ := Metric.mem_nhds_iff.mp f
  refine ⟨min t (r-‖x‖),C,lt_min j (sub_pos.mpr q),c,
    (le_sub_iff_add_le.mp (min_le_right _ _)),?_⟩
  filter_upwards [p] with i k z m
  exact (e k (w (ball_subset_ball (min_le_left _ _) m))).le

public lemma upper_patch (h : Regular l Y H y) :
    ∃ t M : ℝ, 0 < t ∧ ∀ᶠ i in l, ∀ z ∈ ball y t, ‖Y i z‖ ≤ M := by
  unfold Regular at h
  obtain ⟨P,p,Q,f,e⟩ := eventually_prod_iff.mp
    (h.norm.eventually (gt_mem_nhds (lt_add_one ‖H y‖)))
  obtain ⟨t,j,w⟩ := Metric.mem_nhds_iff.mp f
  refine ⟨t,‖H y‖+1,j,?_⟩
  filter_upwards [p] with i k z m
  exact (e k (w m)).le

public lemma cost (p : 0 < s) (q : 0 < C) (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ε^2*π*M < s^2*π*C := by
  have f : Tendsto (fun x : ℝ ↦ x^2*π*M) (𝓝 0) (𝓝 (0^2*π*M)) :=
    ((tendsto_id.pow 2).mul_const _).mul_const _
  have g : (0:ℝ)^2*π*M < s^2*π*C := by
    rw [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_mul]
    positivity
  obtain ⟨ε,u,v,w⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioi 0 from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/2))).and
      (eventually_nhdsWithin_of_eventually_nhds (f.eventually (gt_mem_nhds g)))) :
        ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi 0 ∧ x < 1/2 ∧ x^2*π*M < s^2*π*C).exists
  exact ⟨ε,u,v.le,w⟩

/-- The lower bound holds simultaneously for every time and any disk
on which the normalized test has the stated bound. -/
public theorem bounded (s₀ : InfiniteReturns c) (b : 1 ≤ B)
    (T : Tested c κ₀ l Z₀ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ {x H},
    ‖x‖ < r → H x ≠ 0 → Regular l (forms c κ₀ Z₀) H x →
    ∀ M t : ℝ, 0 < t → ∃ ε : ℝ, 0 < ε ∧ ε ≤ t ∧ ∀ᶠ i in l, ∀ j ≤ κ₀ i,
      (∀ z ∈ ball (critical j c/critical (κ₀ i) c) ε, ‖forms c κ₀ Z₀ i z‖ ≤ M) →
      ε ≤ ‖dyn c (j+1)‖ := by
  obtain ⟨A,a,Ω⟩ := FlightWindow.source b
  have a₀ := one_pos.trans_le a
  refine ⟨1/(256*A),by positivity,?_⟩
  intro x H q h f M t₀ t₁
  obtain ⟨s,C,p,u,g,D⟩ := lower_patch q h f
  obtain ⟨d,v,w,y⟩ := cost p u |M|
  let ε := min d t₀
  have e : 0 < ε := lt_min v t₁
  have e₀ : ε ≤ d := min_le_left _ _
  have y₀ : ε^2*π*M < s^2*π*C := lt_of_le_of_lt (le_trans
    (mul_le_mul_of_nonneg_left (le_abs_self M) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ e.le e₀ 2) Real.pi_pos.le) (abs_nonneg _))) y
  obtain ⟨X₀,t,X⟩ := T.budgets
  refine ⟨ε,e,min_le_right _ _,?_⟩
  filter_upwards [D,t.eventually (gt_mem_nhds (sub_pos.mpr y₀))] with i k m j n J
  by_contra! L
  have W := compare (Ω s₀ (T.shield i) (norm_nonneg _)) n (X i) L (e₀.trans w) p g k J
  exact m.not_ge (sub_le_iff_le_add'.mpr W)

/-- Once a normalized differential has a nonzero regular value close
to the origin, all visits to any compact region of regular values
have derivatives bounded below. The bound also holds in a fixed
neighborhood of the region. -/
public theorem strong (s₀ : InfiniteReturns c) (b : 1 ≤ B)
    (T : Tested c κ₀ l Z₀ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ {x H},
    ‖x‖ < r → H x ≠ 0 → Regular l (forms c κ₀ Z₀) H x →
    ∀ {W : Set ℂ}, IsCompact W → (∀ y ∈ W, Regular l (forms c κ₀ Z₀) H y) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in l, ∀ j ≤ κ₀ i, ∀ y ∈ W,
      dist (critical j c/critical (κ₀ i) c) y < ε → ε ≤ ‖dyn c (j+1)‖ := by
  obtain ⟨r,h,G⟩ := bounded s₀ b T
  refine ⟨r,h,?_⟩
  intro x H a d f W K F
  refine K.induction_on (p:=fun E ↦ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in l, ∀ j ≤ κ₀ i, ∀ y ∈ E,
    dist (critical j c/critical (κ₀ i) c) y < ε → ε ≤ ‖dyn c (j+1)‖) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ _ _ h ↦ (notMem_empty _ h).elim⟩
  · rintro S U l₀ ⟨ε,p,P⟩
    refine ⟨ε,p,?_⟩
    filter_upwards [P] with i k j n y m
    exact k j n y (l₀ m)
  · rintro S U ⟨ε,p,P⟩ ⟨δ,q,Q⟩
    have e : min ε δ ≤ ε := min_le_left _ _
    have v : min ε δ ≤ δ := min_le_right _ _
    refine ⟨min ε δ,lt_min p q,?_⟩
    filter_upwards [P,Q] with i k u j n y m l
    rcases m with m|m
    · exact e.trans (k j n y m (l.trans_le e))
    exact v.trans (u j n y m (l.trans_le v))
  intro y m
  obtain ⟨t,M,p,P⟩ := upper_patch (F _ m)
  obtain ⟨ε,e,j,J⟩ := G a d f M (t/4) (by positivity)
  refine ⟨ball y (t/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos p)),ε,e,?_⟩
  filter_upwards [P,J] with i k u j₀ n z v w
  refine u j₀ n fun a h ↦ k a (ball_subset_ball' ?_ h)
  rw [mem_ball] at v
  linarith only [v,w,j,dist_triangle (critical j₀ c/critical (κ₀ i) c) z y]

end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
