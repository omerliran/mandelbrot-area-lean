module

public import MandelbrotArea.RimReturnPlaneRootOnce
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
# Uniform separation for one of the two signs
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- Either sign is usable except possibly one. The choice sees
all posts in the given interval, irrespective of their derivatives. -/
public theorem choose (h : 1 ≤ K) (t : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c p v : ℂ} {k n m : ℕ} {G : ℂ → ℂ},
      InfiniteReturns c → Marker c k n G p v K → n ≤ m →
      (∀ a ≤ m, d*‖critical k c‖ ≤ ‖critical a c‖) →
      ∃ x : ℂ, x^2 = G 0 ∧ ‖x‖ ≤ K ∧ Punctured.separated c k (m+1) x δ := by
  obtain ⟨D,d₀,F⟩ := root_gap h t
  obtain ⟨r,r₀,L⟩ := once h t
  let δ := min D r
  have P : 0 < δ := lt_min d₀ r₀
  have J : δ ≤ r := min_le_right ..
  refine ⟨δ,P,?_⟩
  intro c p v k n m G s w l H
  obtain ⟨x,g⟩ := Ramified.root 0 (G 0)
  rw [quad,add_zero] at g
  have q : (-x)^2 = G 0 := by rw [neg_sq,g]
  have E : δ ≤ ‖x‖ := by
    rw [← dist_zero_left]
    apply (min_le_left ..).trans
    apply F s w g
    rw [mul_zero,iterate_succ_apply,quad,zero_pow (by decide),zero_add,← critical_eq]
    exact H _ l
  by_cases U : ∀ i < m+1, δ ≤ dist (Moment.point c k i) x
  · exact ⟨x,g,root_size h w g,E,U⟩
  push Not at U
  obtain ⟨i,a,b⟩ := U
  refine ⟨-x,q,root_size h w q,by simpa only [norm_neg] using E,?_⟩
  intro j e
  change δ ≤ dist (Moment.point c k j) (-x)
  rcases lt_trichotomy i j with y|rfl|y
  · exact J.trans (L s w g q y (fun l u ↦ H l (by omega)) (b.trans_le J))
  · have X := dist_triangle_left x (-x) (Moment.point c k i)
    rw [dist_eq_norm x (-x),sub_neg_eq_add,← two_mul,norm_mul,Complex.norm_ofNat] at X
    linarith only [X,b,E]
  · exact le_of_not_gt fun Q ↦ b.not_ge
      (J.trans (L s w q g y (fun l u ↦ H l (by omega)) (Q.trans_le J)))

public lemma floor (s : InfiniteReturns c) (p : 0 < B)
    (h : WideFlat.Shield c m ‖critical k c‖ B) (a : j ≤ m) :
    Real.sqrt (1/(B*scaleCost))*‖critical k c‖ ≤ ‖critical j c‖ := by
  obtain ⟨x,⟨i,f,g⟩,b⟩ := first_root s.exceptional_mem.2 j
  have u := h x ⟨i,f.trans a,g⟩
  have Q := one_pos.trans_le scale_one
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < B*scaleCost)]
  linarith only [u,mul_le_mul_of_nonneg_left b p.le]
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
