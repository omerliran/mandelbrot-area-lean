module

public import MandelbrotArea.RimReturnPlaneOscillationScalar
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
# Reliability of the reciprocal derivatives on all prefixes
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
namespace Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}

/-- Uniformly stable phase derivatives on the whole history,
including any portion after the pair. -/
public theorem nearby (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε)
    (g : 0 < γ) (w : γ ≤ 1) :
    ∃ δ d : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ 0 < d ∧
      ∀ {k i j : ℕ} {R : ℝ}, Moving c k i j B T L α ε R d →
        ∀ a ∈ closedBall c (δ*R), ∀ n ≤ k,
          dyn a n ≠ 0 ∧ ‖dyn a n-dyn c n‖ ≤ γ/16*‖dyn c n‖ ∧
          ‖(dyn a n)⁻¹-(dyn c n)⁻¹‖ ≤ ‖dyn c n‖⁻¹ := by
  obtain ⟨_,μ,_,d,_,_,l,_,q,_,H⟩ := limits s f b t u p v e
  have h : 0 < γ/16 := by positivity
  obtain ⟨σ,m,G⟩ := phase b h
  have Z := one_pos.trans_le u
  let δ := min (1/4) (σ*μ/L)
  have z : 0 < δ := lt_min (by norm_num) (by positivity)
  have y : δ ≤ 1/4 := min_le_left ..
  have V : δ*L ≤ σ*μ := (le_div_iff₀ Z).mp (min_le_right ..)
  refine ⟨δ,d,z,y,q,?_⟩
  intro k i j R P a A n N
  have B₀ := norm_pos_iff.mpr (s.nonzero n)
  have X := (H P).2.2.2
  have Y : μ*weights c n*R ≤ L*‖critical k c‖^2 :=
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (weights_mono c N) l.le).trans X) P.pos.le).trans P.cost
  have J : weights c n*dist a c ≤ σ*‖critical k c‖^2 := by
    apply le_of_mul_le_mul_left _ l
    linarith only [mul_le_mul_of_nonneg_left (mem_closedBall.mp A)
      (mul_pos l (weights_pos c n)).le,mul_le_mul_of_nonneg_left Y z.le,
      mul_le_mul_of_nonneg_right V (sq_nonneg ‖critical k c‖)]
  have D := G s P.shield N J
  have g₀ : γ/16 ≤ 1/2 := by linarith only [w]
  have E : dyn a n ≠ 0 := by
    intro Y₀
    rw [Y₀,zero_sub,norm_neg] at D
    linarith only [D,B₀,mul_le_mul_of_nonneg_right g₀ B₀.le]
  refine ⟨E,D,?_⟩
  have K := Linear.reciprocal (z:=dyn a n) (s.nonzero n) one_ne_zero h.le g₀
    (by simpa only [mul_one] using D)
  rw [one_div,norm_inv] at K
  exact K.trans (mul_le_of_le_one_left (by positivity) (by linarith only [w]))
end Oscillation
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
