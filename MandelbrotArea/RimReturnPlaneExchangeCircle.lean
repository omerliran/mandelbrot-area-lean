module

public import MandelbrotArea.RimReturnPlaneExchangeReference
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
# A finite test on circles away from the critical orbit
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
/-- A circle need only control those paths which stay outside the
moving reference region at all preterminal times. -/
@[expose] public def FreeCircle (c : ℂ) (k : ℕ) (M : ℝ) (x : ℂ) (t ε : ℝ) :=
  ∀ z ∈ sphere x t, Fast c (reference c k M) (critical k c*z)
    (‖critical k c‖*ε) (‖critical k c‖*ε)

@[expose] public def Rings (c : ℂ) (k : ℕ) (M : ℝ) (Γ : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : ℂ, closedBall x δ ⊆ patch c k (1/δ) →
    ∃ t ∈ Icc (δ/2) δ, FreeCircle c k M x t (Γ δ)

public lemma shift_circle (m : z ∈ sphere x t) (p : 0 < t) (q : 0 ≤ r) :
    ∃ y ∈ sphere x r, dist y z = dist r t := by
  let a : ℂ := ((r/t:ℝ):ℂ)
  refine ⟨x + a*(z-x),?_,?_⟩
  · rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_mul,← dist_eq_norm,
      mem_sphere.mp m,show ‖a‖ = r/t by
        unfold a;rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)],div_mul_cancel₀ _ p.ne']
  rw [dist_eq_norm,show x+a*(z-x)-z = (a-1)*(z-x) by ring,norm_mul,← dist_eq_norm z x,
    mem_sphere.mp m,Real.dist_eq]
  unfold a
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    div_sub_one p.ne',abs_div,abs_of_pos p,div_mul_cancel₀ _ p.ne']

public lemma FreeCircle.nearby (p : 0 < t) (m : z ∈ sphere x t) (q : 0 ≤ r)
    (j : dist r t < ε/2) (g : FreeCircle c k M x r ε) :
    Fast c (reference c k M) (critical k c*z) (‖critical k c‖*(ε/2))
      (‖critical k c‖*ε) := by
  obtain ⟨y,y₁,y₂⟩ := shift_circle m p q
  apply (g y y₁).shrink
  apply closedBall_subset_closedBall'
  rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm,dist_comm z y,y₂]
  linarith only [mul_le_mul_of_nonneg_left j.le (norm_nonneg (critical k c))]

public lemma under (u : x ∈ domain l c κ₀ (fun i ↦ κ₀ i+1)) (p : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ < r ∧
      ∀ᶠ i in l, closedBall x δ ⊆ patch c (κ₀ i) (1/δ) := by
  obtain ⟨M,t,w,f,g⟩ := eventually_inside u
  have v := one_pos.trans_le w
  let δ := min (1/M) (min (r/2) (t/2))
  have a : 0 < δ := by unfold δ;positivity
  have b : δ ≤ 1/M := min_le_left _ _
  have y : M ≤ 1/δ := (le_one_div v a).mpr b
  have z : closedBall x δ ⊆ ball x t := closedBall_subset_ball
    (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self f))
  refine ⟨δ,a,b.trans (one_div_le_one_div_of_le zero_lt_one w |>.trans (by norm_num)),
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self p),?_⟩
  exact g.mono fun _ m ↦ (z.trans m).trans (larger v y)

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
