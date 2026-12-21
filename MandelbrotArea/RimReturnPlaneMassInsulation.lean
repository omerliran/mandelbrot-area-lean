module

public import MandelbrotArea.RimReturnPlaneMassEarlier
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
# An empty annulus of arbitrarily large fixed size at early minima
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

/-- A record far above the shielded endpoint has, if it has a root
on the endpoint scale at all, a clear disk of any prescribed multiple
of that scale through all earlier depths. -/
public theorem insulation (b : 1 ≤ B) (d : 1 ≤ K) (t : 4*K ≤ T) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c x : ℂ} {k h : ℕ}, InfiniteReturns c →
      Shielded c k B → h < k →
      (∀ j ≤ h, ‖critical h c‖ ≤ ‖critical j c‖) →
      A*‖critical k c‖ < ‖critical h c‖ →
      (quad c)^[h] x = 0 → dist x c ≤ K*‖critical k c‖^2 →
      RootRing.Empty c h (T*‖critical k c‖^2) := by
  obtain ⟨δ,p,v,F⟩ := avoid_prior
  have G := one_pos.trans_le b
  have U : 1 ≤ T := by linarith only [d,t]
  obtain ⟨A,o,J⟩ := early_cluster b (show 1 ≤ 2*T by linarith only [U]) (div_pos p G)
  refine ⟨A,o,?_⟩
  intro c x k h s E l m P X Y
  let r := ‖critical k c‖
  have a : 0 < r := norm_pos_iff.mpr (s.no_center k)
  have i := sq_pos_of_pos a
  have z := mul_le_mul_of_nonneg_right t i.le
  have f := mul_le_mul_of_nonneg_right U i.le
  have V : dist x c ≤ 2*T*r^2 := by linarith only [Y,z,f,i]
  have e : r^2 ≤ B*dist x c := E h l.le x X
  have q := dist_nonneg (x:=x) (y:=c)
  have j : 0 < dist x c := pos_of_mul_pos_right (i.trans_le e) G.le
  have H {n : ℕ} {y : ℂ} (n' : n ≤ h)
      (W : (quad c)^[n] y = 0) (Z : dist y c ≤ 2*T*r^2) :
      dist y x < δ*dist x c := by
    have N := J (h:=h+1) s E l (fun w g ↦ P.trans_le (m w (Nat.le_of_lt_succ g)))
      (Nat.lt_succ_of_le n') (Nat.lt_succ_self h) W X Z V
    exact N.trans_le ((mul_le_mul_of_nonneg_left e (div_pos p G).le).trans_eq
      (by field_simp))
  have O (y) (W : (quad c)^[h] y = 0) :
      dist y x < dist x c/4 ∨ 2*dist x c < dist y x := by
    by_cases Z : dist y c ≤ 2*T*r^2
    · exact Or.inl ((H le_rfl W Z).trans_le (by linarith only [mul_le_mul_of_nonneg_right v q]))
    right
    linarith only [dist_triangle y x c,Y,z,Z,f,i]
  refine ⟨by have := one_pos.trans_le U; exact mul_pos this i,
    ⟨x,mem_closedBall.mpr (by linarith only [Y,z,f,i]),X⟩,?_,?_⟩
  · intro n L y w W
    have I := F j (dist_comm c x) m O (norm_pos_iff.mpr (s.no_center h)) X L W
    exact I.not_gt (H L.le W (by rw [mul_assoc]; exact (mem_ball.mp w).le))
  intro y w W
  have Q := (O y W).resolve_right
    (not_lt.mpr ((H le_rfl W (by rw [mul_assoc]; exact (mem_ball.mp w).le)).le.trans
      (by linarith only [mul_le_mul_of_nonneg_right v q,q])))
  linarith only [Q,dist_triangle y x c,z,Y,i,f]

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
