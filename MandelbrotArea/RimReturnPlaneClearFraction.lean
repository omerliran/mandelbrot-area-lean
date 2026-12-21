module

public import MandelbrotArea.RimReturnPlaneClearPrior
public import MandelbrotArea.RimReturnPlaneSeparatorPrefix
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
# Every nearby preimage has a strong visit in each fixed initial fraction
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

/-- Compare the time of a preimage itself, even beyond the horizon
of the original shielding, with an earlier strong visit. -/
public theorem fraction (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (a : 1 ≤ C) (N : ℕ) :
    ∃ A η d : ℝ, 1 ≤ A ∧ 0 < η ∧ 0 < d ∧ ∀ {k i : ℕ} {x : ℂ},
      Shielded c k B → ‖critical k c‖ < d →
      (quad c)^[i] x = 0 → dist x c ≤ C*‖critical k c‖^2 →
        ∃ j, N*(j+1) ≤ min (i+1) (k+1) ∧ ‖critical j c‖ ≤ A*‖critical k c‖ ∧
          η ≤ ‖dyn c (j+1)‖ := by
  obtain ⟨T,_,t,_,H⟩ := prior s f b a
  obtain ⟨K,η,u,p,G⟩ := Revisit.Separator.early_strong s f
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b) N
  obtain ⟨M,F⟩ := eventually_atTop.mp G
  obtain ⟨m,_,E⟩ := Finset.exists_min_image (Finset.range (M+1))
    (fun j ↦ ‖critical j c‖) ⟨0,Finset.mem_range.mpr (by omega)⟩
  have v := one_pos.trans_le t
  refine ⟨K*T,η,‖critical m c‖/T,one_le_mul_of_one_le_of_one_le u t,p,
    div_pos (norm_pos_iff.mpr (s.no_center _)) v,?_⟩
  intro k i x U q X Y
  obtain ⟨j,l,Z,_⟩ := H U X Y
  let h := min j k
  have R : ‖critical h c‖ ≤ T*‖critical k c‖ := by
    unfold h
    rcases le_total j k with g|g
    · rwa [min_eq_left g]
    rw [min_eq_right g]
    exact le_mul_of_one_le_left (norm_nonneg _) t
  have D : M ≤ h := by
    by_contra! e
    exact ((lt_div_iff₀' v).mp q).not_ge
      ((E h (Finset.mem_range.mpr (by omega))).trans R)
  obtain ⟨n,g,W,J⟩ := F h D (transfer_shield U (min_le_right ..) R)
  refine ⟨n,?_,?_,J⟩
  · have P := Nat.mul_le_mul_right (n+1) (show N ≤ 2^(N+1) from
      (Nat.le_succ N).trans Nat.lt_two_pow_self.le)
    exact P.trans (g.trans (by unfold h;omega))
  rw [mul_assoc]
  exact W.trans (mul_le_mul_of_nonneg_left R (zero_le_one.trans u))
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
