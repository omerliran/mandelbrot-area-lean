module

public import MandelbrotArea.RimReturnPlanePunctureLaw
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
# All finite boundary values over regular points lie in one countable set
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
public lemma Law.controlled (p : Law f H U O a) (h : x ∈ O) (j : y ∈ O) (q : Pair U f x y) (m : H y ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ r ε : ℝ, 0 < r → 0 < ε →
      ∃ z ∈ U, dist x z < r ∧ dist (f z) y < ε ∧ ‖deriv f z‖ < K := by
  let T (d : ℂ × ℂ) := ‖a*H d.1/H d.2‖
  have t₁ : ContinuousAt (fun d : ℂ × ℂ ↦ H d.1) (x,y) :=
    (p.form.hol x h).continuousAt.comp continuousAt_fst
  have t₂ : ContinuousAt (fun d : ℂ × ℂ ↦ H d.2) (x,y) :=
    (p.form.hol y j).continuousAt.comp continuousAt_snd
  have c : ContinuousAt T (x,y) := ((t₁.const_mul a).div t₂ m).norm
  have t : 0 ≤ T (x,y) := norm_nonneg _
  refine ⟨T (x,y)+2,by positivity,?_⟩
  intro r ε b g
  have E : ∀ᶠ d in 𝓝 (x,y), dist x d.1 < r ∧ dist d.2 y < ε ∧ H d.2 ≠ 0 ∧
      T d < T (x,y)+1 := by
    exact ((continuous_const.dist continuous_fst).continuousAt.eventually
      (gt_mem_nhds (by simpa using b))).and
      (((continuous_snd.dist continuous_const).continuousAt.eventually
        (gt_mem_nhds (by simpa using g))).and
          ((t₂.eventually_ne m).and (c.eventually (gt_mem_nhds (lt_add_one _)))))
  have V : ∀ᶠ d in 𝓝 (x,y), d.1 ∈ O ∧ d.2 ∈ O :=
    (continuous_fst.continuousAt.eventually (p.form.op.eventually_mem h)).and
      (continuous_snd.continuousAt.eventually (p.form.op.eventually_mem j))
  obtain ⟨_,⟨z,u,rfl⟩,⟨e,v,d,l⟩,i,k⟩ :=
    ((mem_closure_iff_frequently.mp q).and_eventually (E.and V)).exists
  refine ⟨z,u,e,v,?_⟩
  have F : ‖deriv f z‖^2 = T (z,f z) := by
    rw [← norm_pow,show (deriv f z)^2 = a*H z/H (f z) from (eq_div_iff d).mpr (p.balance z u i k)]
  change T (z,f z) < _ at l
  nlinarith only [F,l,sq_nonneg (‖deriv f z‖-1)]


/-- At regular source points every finite cluster value belongs
to a single closed countable set. -/
public theorem countable_pairs (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ i, Shielded c (κ₀ i) B) (t : ∀ i, ν₀ i ≤ κ₀ i)
    (p : Law f H (sheet (L:Filter ι) (returns c κ₀ ν₀)) O a)
    (v : ∀ z ∈ sheet (L:Filter ι) (returns c κ₀ ν₀),
      Regular (L:Filter ι) (returns c κ₀ ν₀) f z ∧
      Regular (L:Filter ι) (deriv ∘ returns c κ₀ ν₀) (deriv f) z) :
    ∃ E : Set ℂ, E.Countable ∧ IsClosed E ∧
      ∀ x ∈ O, x ∉ sheet (L:Filter ι) (returns c κ₀ ν₀) →
      ∀ y, Pair (sheet (L:Filter ι) (returns c κ₀ ν₀)) f x y → y ∈ E := by
  refine ⟨_,p.form.small_bad.union (post_countable L s b h),
    p.form.open_good.isClosed_compl.union (clear_open _ _ _).isClosed_compl,?_⟩
  intro x w n y P
  by_cases m : y ∈ Form.good H O
  · right
    rintro ⟨ε,e,g⟩
    obtain ⟨K,a,T⟩ := p.controlled w m.1 P m.2
    obtain ⟨z,q,C,F,G⟩ := T (ε/2/(4*K)) (ε/2) (by positivity) (half_pos e)
    exact n (capture s t e a g q (v z q).1 (v z q).2 F G (mem_ball.mpr C))
  exact Or.inl m

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
