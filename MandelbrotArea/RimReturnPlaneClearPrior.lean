module

public import MandelbrotArea.RimReturnPlaneClearBranch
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
# Strong visits before every nearby preimage of zero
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

/-- A strong visit occurs through the depth of every preimage at
bounded distance in the units of a shielded return. No derivative
or spacing assumption is imposed on the preimage. -/
public theorem prior (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ ∀ {k i : ℕ} {x : ℂ}, Shielded c k B →
      (quad c)^[i] x = 0 → dist x c ≤ C*‖critical k c‖^2 →
        ∃ j ≤ i, ‖critical j c‖ ≤ A*‖critical k c‖ ∧ η ≤ ‖dyn c (j+1)‖ := by
  obtain ⟨A,K,t,u,H⟩ := compare_record b a
  obtain ⟨T,d,v,q,G⟩ := prior_minimum s f b t
  obtain ⟨L,η,y,r,F⟩ := Subperiod.retained
  let R := max (K*T) (‖critical 0 c‖/d)
  have z : 1 ≤ R := (one_le_mul_of_one_le_of_one_le u v).trans (le_max_left ..)
  refine ⟨L*R,η,one_le_mul_of_one_le_of_one_le y z,r,?_⟩
  intro k i x U X Y
  have p := norm_pos_iff.mpr (s.no_center k)
  have J : ∃ j < i+1, ‖critical j c‖ ≤ R*‖critical k c‖ := by
    rcases lt_or_ge ‖critical k c‖ d with g|g
    · obtain ⟨h,l,m,Z,W⟩ := G U g
      obtain ⟨j,I,O⟩ := H s U l m Z X Y
      refine ⟨j,Nat.lt_succ_of_le I,O.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left W (zero_le_one.trans u)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left ..) p.le)
    refine ⟨0,Nat.succ_pos _,?_⟩
    have J : ‖critical 0 c‖ ≤ R*d := (div_le_iff₀ q).mp (le_max_right ..)
    exact J.trans (mul_le_mul_of_nonneg_left g (zero_le_one.trans z))
  obtain ⟨j,w,O,E⟩ := F s.exceptional_mem.2 (mul_pos (one_pos.trans_le z) p) J
  exact ⟨j,Nat.le_of_lt_succ w,by rwa [mul_assoc],E⟩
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
