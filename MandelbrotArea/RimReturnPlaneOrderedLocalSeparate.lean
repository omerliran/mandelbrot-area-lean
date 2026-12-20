module

public import MandelbrotArea.RimReturnPlaneOrderedReturnCap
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
# Separation without any global lifting hypothesis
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

public theorem local_apart (L : Ultrafilter ι) (s : InfiniteReturns c)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (h : o ∉ reversible (L:Filter ι) c κ₀)
    (p : 0 < d) (a : 0 < A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in (L:Filter ι), let u := critical (κ₀ i) c
      ∀ (n : ℕ) (f : ℂ → ℂ), Lift c f (u*o) n (‖u‖*d) → Avoid c u (f (u*o)) n A →
      ¬∀ z ∈ ball o (d/2), dist (f (u*z)/u) z < ε := by
  by_contra! H
  let P := fun (i : ι) (m : ℕ) (j : ℕ × (ℂ → ℂ)) ↦
    let u := critical (κ₀ i) c
    Lift c j.2 (u*o) j.1 (‖u‖*d) ∧ Avoid c u (j.2 (u*o)) j.1 A ∧
      ∀ z ∈ ball o (d/2), dist (j.2 (u*z)/u) z < resolution m
  have E (m : ℕ) : ∀ᶠ i in (L:Filter ι), ∃ j, P i m j := by
    filter_upwards [H _ (resolution_pos m)] with i w
    dsimp only at w
    push Not at w
    obtain ⟨n,f,g,r,F⟩ := w
    exact ⟨(n,f),g,r,F⟩
  obtain ⟨J,t,y⟩ := diagonal_choice E q (fun i ↦ norm_pos_iff.mpr (s.no_center _))
  obtain ⟨F,k⟩ := Continuation.select y
  apply h
  refine ⟨fun i ↦ (F i).1,?_⟩
  refine ⟨d/2,A,half_pos p,a,fun i ↦ (F i).2,?_,?_⟩
  · filter_upwards [k] with i r
    have U := norm_pos_iff.mpr (s.no_center (κ₀ i))
    exact ⟨recenter r.1 (mul_pos U (half_pos p)) (by
      rw [dist_self,add_zero];exact mul_le_mul_of_nonneg_left (half_le_self p.le) U.le),r.2.1⟩
  intro z l
  apply Metric.tendsto_nhds.mpr
  intro ε w
  filter_upwards [k,(resolution_lim.comp t).eventually (gt_mem_nhds w)] with i u r
  exact (u.2.2 z l).trans r

public theorem local_separate (L : Ultrafilter ι) (s : InfiniteReturns c)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (h : o ∉ reversible (L:Filter ι) c κ₀)
    (p : 0 < d) (a : 0 < A) (r : 0 < K) : Continuation.apart (L:Filter ι) c κ₀ o d K A := by
  obtain ⟨ε,y,j⟩ := local_apart (o:=o) L s q h p a
  let η := min (ε/d) (1/2)
  have t : 0 < η := by unfold η; positivity
  have i : η ≤ 1/2 := min_le_right _ _
  have W : d*η ≤ ε := by
    rw [mul_comm,← le_div_iff₀ p]
    exact min_le_left _ _
  refine ⟨η/(64*K),by positivity,?_⟩
  filter_upwards [j] with l F
  let u := critical (κ₀ l) c
  have U : u ≠ 0 := s.no_center _
  have T {n m : ℕ} {G H : ℂ → ℂ} (g : Safe c u o d K A n G)
      (f : Safe c u o d K A m H) (c₁ : Close G H (η/(64*K))) : n ≤ m := by
    by_contra! r
    obtain ⟨φ,L₀,C,D⟩ := difference U p r g f.family f.right t i c₁
    exact F _ _ L₀ C (fun z w ↦ (D z w).trans_le W)
  intro _ n m G H g f c₁
  have Z := (T g f c₁).antisymm (T f g c₁.symm)
  subst m
  exact ⟨rfl,coincidence U p g.family g.right f.right t i c₁.symm⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
