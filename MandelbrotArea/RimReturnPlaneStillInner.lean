module

public import MandelbrotArea.RimReturnPlaneStillOuter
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

import Mathlib.Analysis.Complex.Liouville
/-!
# Inner motion at a small terminal response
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

namespace Clear
namespace Still
open Revisit Pivot

public lemma peak (c : ℂ) (i : ℕ) :
    ∃ j ≤ i, ∀ l ≤ i, ‖partialSum c (l+1)‖ ≤ ‖partialSum c (j+1)‖ := by
  obtain ⟨j,H,M⟩ := (Finset.range (i+1)).exists_max_image
    (fun j ↦ ‖partialSum c (j+1)‖) ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  exact ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp H),
    fun l t ↦ M l (Finset.mem_range.mpr (Nat.lt_succ_of_le t))⟩

public lemma response (s : InfiniteReturns c) (b : 1 ≤ B) (U : Shielded c k B) (I : i ≤ k)
    (p : 0 ≤ ε) (v : 0 ≤ C)
    (h : ‖critical i a-critical i c‖ ≤ C*‖dyn c i‖)
    (y : C*‖dyn c (i+1)‖ ≤ ε/(B*scaleCost)*‖critical k c‖^2) :
    ‖critical i a-critical i c‖ ≤ ε*‖critical k c‖ := by
  have r := norm_pos_iff.mpr (s.no_center i)
  have m := Pivot.floor s b U I
  have q := one_pos.trans_le (one_le_mul_of_one_le_of_one_le b Rescaling.Span.scale_one)
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,
    div_mul_eq_mul_div,le_div_iff₀ q] at y
  apply h.trans
  apply le_of_mul_le_mul_left _ (mul_pos q r)
  linarith only [y,mul_le_mul_of_nonneg_left m (show 0 ≤ ε*‖critical k c‖ by positivity),
    mul_nonneg (mul_nonneg (mul_nonneg q.le r.le) v) (norm_nonneg (dyn c i))]

public theorem inner (b : 1 ≤ B) (u : 1 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {ε : ℝ}, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ {c a : ℂ} {k i : ℕ} {R : ℝ},
      InfiniteReturns c → Shielded c k B → i ≤ k →
      weights c i*R ≤ L*‖critical k c‖^2 →
      (∀ j ≤ i, ‖dyn c (i+1)‖*‖partialSum c (j+1)‖*R ≤ η*‖critical k c‖^2) →
      dist a c ≤ δ*R → ‖critical i a-critical i c‖ ≤ ε*‖critical k c‖ := by
  obtain ⟨K,t,G⟩ := cost b
  have p := one_pos.trans_le t
  have g := one_pos.trans_le u
  let D := Real.exp 1
  have l : 1 ≤ D := Real.one_le_exp_iff.mpr zero_le_one
  have o := one_pos.trans_le l
  let δ := 1/(K*D*L)
  have A : δ*K*D*L = 1 := by unfold δ;field_simp
  have v : δ ≤ 1 := (div_le_one (by positivity : 0 < K*D*L)).mpr
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le t l) u)
  have V : 0 < δ := by unfold δ; positivity
  refine ⟨δ,V,v,?_⟩
  intro ε e
  have q := one_pos.trans_le (one_le_mul_of_one_le_of_one_le b Rescaling.Span.scale_one)
  refine ⟨ε/(B*scaleCost)/(K*D),by positivity,?_⟩
  intro c a k i R s U I F Y W
  obtain ⟨j,J,M⟩ := peak c i
  have H : K*weights c i*dist a c*D ≤ ‖critical k c‖^2 := by
    have m := weights_pos c i
    linarith only [mul_le_mul_of_nonneg_left W (show 0 ≤ K*weights c i*D by positivity),
      mul_le_mul_of_nonneg_left F (show 0 ≤ δ*K*D by positivity),
      congrArg (· * ‖critical k c‖^2) A]
  have P : K*weights c i*dist a c ≤ 1*‖critical k c‖^2 := by
    rw [one_mul]
    exact (le_mul_of_one_le_right (by have := weights_pos c i; positivity) l).trans H
  have Z := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (partialSum_le (Nat.succ_le_succ J)) p.le)
    (dist_nonneg (x:=a) (y:=c))) o.le).trans H
  apply response s b U I e.le (by positivity) (G s U I M P Z)
  have w : dist a c ≤ R := W.trans (mul_le_of_le_one_left
    (nonneg_of_mul_nonneg_right (dist_nonneg.trans W) V) v)
  have E := Y j J
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos p o)] at E
  change K*‖partialSum c (j+1)‖*dist a c*D*‖dyn c (i+1)‖ ≤ _
  linarith only [E,mul_le_mul_of_nonneg_left w
    (show 0 ≤ K*‖partialSum c (j+1)‖*D*‖dyn c (i+1)‖ by positivity)]
end Still
end Clear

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
