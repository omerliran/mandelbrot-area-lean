module

public import MandelbrotArea.RimReturnPlaneCouplingSum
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
# Couple every later signed sum without an absolute mass bound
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
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

namespace Coupling

/-- Combine the telescoping estimate and derivative-ratio
distortion. This part does not require failure of coverage. -/
public theorem transfer (Ω : Source c k ‖critical k c‖ R A B δ)
    (H : Bound c k K) (q : 1 ≤ A) (p : 0 < ν) (w : 6144*ν ≤ 1)
    (U : x ∈ ball c (ν*R)) (L : (quad c)^[j] x = critical i c) (N : h+j ≤ k) :
    ‖dyn c i*partialSum c (h+i+1) - dyn c j*partialSum c (h+j+1)‖ ≤
      ‖deriv (critical i) c - deriv (critical j) c‖ + 6152*ν*‖dyn c j‖*K := by
  have O := Ω.returns
  have J := propagation Ω q p w U L N
  rw [start_delta O] at J
  have G := finish O H N (shifted_ratio Ω p (by linarith only [p,w]) U L N)
  have W : ‖critical k c‖^2 * (∑ i ∈ Finset.range (h+j), ‖velocity c i‖) ≤ K := by
    apply le_trans _ H.total
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (N.trans (Nat.le_succ _)))
      (fun _ _ _ ↦ norm_nonneg _)
  have D := (norm_sub_norm_le _ _).trans J
  have X := (norm_sub_norm_le _ _).trans G
  linarith only [D,X,mul_le_mul_of_nonneg_left W (show 0 ≤ ν*‖dyn c j‖ by positivity)]

/-- Compare *all* later signed sums. The common scale K can be
much smaller than the sum of the inverse derivative norms. -/
public theorem coupled (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (g : 0 < η) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ} {K : ℝ}, Shielded c k B →
      Bound c k K → i ≤ j → j ≤ k → η ≤ ‖dyn c (j+1)‖ →
      ‖critical i c‖ ≤ T*‖critical k c‖ → ‖critical j c‖ ≤ T*‖critical k c‖ →
      dist (critical i c) (critical j c) ≤ δ*‖critical k c‖ →
      ∀ h : ℕ, h+j ≤ k →
        ‖dyn c (i+1)*partialSum c (h+i+1)-dyn c (j+1)*partialSum c (h+j+1)‖ ≤ ε*K := by
  obtain ⟨θ,h₀,Q₀⟩ := clearance b
  obtain ⟨d,y,F⟩ := base s f b t h₀ (half_pos e)
  obtain ⟨A,a,H⟩ := FlightWindow.source b
  let C := 256*scaleCost*(T^2*B)^2
  have o := one_pos.trans_le Span.scale_one
  have u := one_pos.trans_le b
  have z := one_pos.trans_le t
  have P := one_pos.trans_le a
  have G : 0 < C := by unfold C; positivity
  let ν := min (1/6144) (ε/(12304*C))
  have p : 0 < ν := by unfold ν;positivity
  have w : 6144*ν ≤ 1 := by linarith only [show ν ≤ 1/6144 from min_le_left ..]
  have W : ν*(12304*C) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨min d (ν*η/(16*T*A)),by positivity,?_⟩
  intro k i j K Z D I J E X Y Q h N
  have l := positive D
  have Ω := H s Z (norm_nonneg _)
  have V := F Z l D.total (Q₀ s Z D).le I J X Y (Q.trans (mul_le_mul_of_nonneg_right (min_le_left ..)
    (norm_nonneg _)))
  have T₀ : ‖Moment.point c k j‖ ≤ T := by
    rwa [Moment.point,norm_div,div_le_iff₀ Ω.pos]
  obtain ⟨x,U,M⟩ := Duo.lift_point t a p (by linarith only [w,p]) Ω J E T₀
    (((div_le_iff₀ Ω.pos).mpr Q).trans (min_le_right ..))
  have L : (quad c)^[j+1] x = critical (i+1) c := by
    rw [iterate_succ_apply',M]
    rfl
  cases h with
  | zero =>
    rw [reaction (s.nonzero _),reaction (s.nonzero _),add_sub_add_right_eq_sub] at V
    rw [zero_add,zero_add]
    exact V.trans (mul_le_mul_of_nonneg_right (half_le_self e.le) l.le)
  | succ h =>
    have S := transfer Ω D a p w U L (h:=h) (by omega)
    rw [show h+1+i=h+(i+1) by omega,show h+1+j=h+(j+1) by omega]
    have R : ‖dyn c (j+1)‖ ≤ C := ceiling s b t Z J Y
    linarith only [S,V,mul_le_mul_of_nonneg_right W l.le,
      mul_le_mul_of_nonneg_right R (mul_pos p l).le]
end Coupling
end Allowance
end Intervals
end Response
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
