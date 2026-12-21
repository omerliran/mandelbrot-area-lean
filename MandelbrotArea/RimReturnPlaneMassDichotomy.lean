module

public import MandelbrotArea.RimReturnPlaneMassInsulation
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

/-!
# A phase derivative test at early record minima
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

/-- Absence of terminal roots gives a quantitative estimate without
requiring univalence on the disk or clearance of earlier roots. -/
public lemma terminal_free (s : InfiniteReturns c) (p : 0 < r)
    (m : ∀ i ≤ h, ‖critical h c‖ ≤ ‖critical i c‖)
    (Y : ¬∃ x, (quad c)^[h] x = 0 ∧ dist x c ≤ 2*r) :
    r*‖dyn c h‖ ≤ 256*‖critical h c‖ := by
  have d := norm_pos_iff.mpr (s.no_center h)
  let f : ℂ → ℂ := (quad c)^[h]
  have M (x : ℂ) (X : x ∈ ball c r) : ‖critical h c‖/64 ≤ ‖f x‖ := by
    by_contra! w
    have q := mem_ball.mp X
    obtain ⟨y,W,L⟩ := Growth.accurate_zero (show 0 < ‖critical h c‖/32 by positivity)
      (c:=c) (x:=x) (i:=h) rfl (show ‖f x‖ < _ by linarith only [d,w])
      (fun n U ↦ by linarith only [m n U])
    have J : ‖f x‖*dist x c < ‖critical h c‖/64*r :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos w.le q dist_nonneg (by positivity)
    have N : dist y x ≤ r := by
      apply le_of_mul_le_mul_left _ d
      linarith only [L.trans_lt J,mul_pos d p]
    exact Y ⟨y,W,by linarith only [dist_triangle y x c,N,q]⟩
  have U (x) (X : x ∈ ball c r) := (show 0 < ‖critical h c‖/64 by positivity).trans_le (M x X)
  have J : AnalyticOnNhd ℂ f (ball c r) := (iterate_entire c h).mono (subset_univ _)
  have V := J.inv fun _ v ↦ norm_pos_iff.mp (U _ v)
  have X := Revisit.half_derivative p V (M:=64/‖critical h c‖) (fun x g ↦ by
    rw [Pi.inv_apply,norm_inv,← one_div,div_le_div_iff₀ (U x g) d]
    linarith only [M x g]) (mem_closedBall_self (half_pos p).le)
  rw [deriv_inv'' (J c (mem_ball_self p)).differentiableAt
    (norm_pos_iff.mp (U _ (mem_ball_self p))),norm_div,norm_neg,norm_pow,
    show f c = critical h c from (critical_eq h c).symm,
    show deriv f c = dyn c h from (state c c h).2.deriv] at X
  field_simp at X
  linarith only [X]

/-- At sufficiently early minima either the phase logarithmic slope
is small on the final scale, or both the source and the parameter
estimates are available on an enlarged scale. -/
public theorem split (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {k h : ℕ}, InfiniteReturns c →
      Shielded c k B → h < k → (∀ j ≤ h, ‖critical h c‖ ≤ ‖critical j c‖) →
      A*‖critical k c‖ < ‖critical h c‖ →
      T*‖critical k c‖^2*‖dyn c h‖ ≤ 256*‖critical h c‖ ∨
        (InjOn ((quad c)^[h]) (ball c (T*‖critical k c‖^2)) ∧
        LastDisk.Clear c h (Real.sqrt (T*‖critical k c‖^2))) := by
  obtain ⟨K,a,G⟩ := RootRing.injective
  let D := max (8*T) (max (K*T) (LastDisk.width*T))
  have u : 8*T ≤ D := le_max_left ..
  have i : K*T ≤ D := (le_max_left ..).trans (le_max_right ..)
  have j : LastDisk.width*T ≤ D := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨A,o,F⟩ := insulation b (show 1 ≤ 2*T by linarith only [t])
    (show 4*(2*T) ≤ D by linarith only [u])
  refine ⟨A,o,?_⟩
  intro c k h s H l m P
  let r := T*‖critical k c‖^2
  have R := norm_pos_iff.mpr (s.no_center k)
  have p : 0 < r := mul_pos (one_pos.trans_le t) (sq_pos_of_pos R)
  by_cases Y : ∃ x, (quad c)^[h] x = 0 ∧ dist x c ≤ 2*r
  · obtain ⟨x,X,V⟩ := Y
    have E := F s H l m P X (by rw [mul_assoc]; exact V)
    have Z : 0 < D := by linarith only [u,t]
    refine Or.inr ⟨(G E).mono (ball_subset_ball ?_),Real.sqrt_pos.mpr p,?_⟩
    · rw [le_div_iff₀ (one_pos.trans_le a)]
      linarith only [mul_le_mul_of_nonneg_right i (sq_nonneg ‖critical k c‖)]
    intro n e w W
    rw [Real.sq_sqrt p.le]
    apply lt_of_lt_of_le _ (not_lt.mp (fun v ↦ E.earlier n e w (mem_ball.mpr v) W))
    unfold r
    linarith only [mul_le_mul_of_nonneg_right j (sq_nonneg ‖critical k c‖),E.pos]
  exact Or.inl (terminal_free s p m Y)

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
