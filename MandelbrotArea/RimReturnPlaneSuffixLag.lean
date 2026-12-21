module

public import MandelbrotArea.RimReturnPlaneSuffixShield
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
# A strong period inside the lag of the same encounter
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

namespace Suffix
open Gap.ContactsAtScale
variable {β τ₀ : ℝ} {y₀ : ℂ} {G₁ : ℂ → ℂ}
variable {Z₁ X₁ : ℕ → ℂ} {U₀ : ℕ → ℝ}
open Intervals Intervals.Allowance Intervals.Allowance.Tangent
open Intervals.Allowance.Tangent.Signed
variable {D₅ E₅ F₅ R₅ : ℝ}

public lemma short (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (M : ℝ) (N : ℕ) (q : 0 < N) :
    ∃ A η d : ℝ, 1 ≤ A ∧ 0 < η ∧ 0 < d ∧ ∀ {k n i : ℕ} {t R : ℝ},
      Shielded c k B → ‖critical k c‖ < d →
      Contact c n i t R → R*weights c (n-i) ≤ M*‖critical k c‖^2 →
        ∃ h, N*(h+1) ≤ n-i ∧ ‖critical h c‖ ≤ A*‖critical k c‖ ∧ η ≤ ‖dyn c (h+1)‖ := by
  obtain ⟨A,η,d,z,y,p,G⟩ := Clear.through s f b (le_max_left (1:ℝ) M) N
  refine ⟨A,η,d,z,y,p,?_⟩
  intro k n i t R U v X Y
  by_contra! e
  have J : Absent c k ((n-i)/N) A η := by
    intro j l w
    have Z := (Nat.mul_le_mul_left N (show j+1 ≤ (n-i)/N from l)).trans
      (Nat.mul_div_le (n-i) N)
    by_contra! m
    exact (e j Z m).not_ge w
  exact X.loss ((G U v J (n-i) (Nat.lt_mul_div_succ _ q).le).1.mono
    (ball_subset_ball (Y.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))))

/-- The same hypotheses at a short prefix give the obstruction
together with a strong period inside an arbitrary fraction of its lag. -/
public theorem lag (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t₀ : 0 < T) (m : 1 ≤ M) (N : ℕ) (q : 0 < N) :
    ∃ α K A η d : ℝ, 0 < α ∧ 0 < K ∧ 1 ≤ A ∧ 0 < η ∧ 0 < d ∧
    ∀ᶠ n in atTop, ∀ {k : ℕ}, n ≤ k → Shielded c k B → ‖critical k c‖ < d →
      ‖dyn c (n+1)‖ ≤ T → proximity c n*weights c n ≤ M*‖critical k c‖^2 →
      ∃ i h, Contact c n i (α*‖critical k c‖) (K*proximity c n) ∧
        N*(h+1) ≤ n-i ∧ ‖critical h c‖ ≤ A*‖critical k c‖ ∧ η ≤ ‖dyn c (h+1)‖ := by
  obtain ⟨α,p,e,F⟩ := Extension.base b
  let Z := 16*M/α^2
  have z : 1 ≤ Z := by
    rw [show Z = 16*M/α^2 from rfl,le_div_iff₀ (by positivity)]
    linarith only [m,pow_le_pow_left₀ p.le e 2]
  let K := 212336640*Z
  have g : 0 < K := by unfold K;linarith only [z]
  obtain ⟨A,η,d,a,x,y,G⟩ := short s f b (K*M) N q
  refine ⟨α,K,A,η,d,p,g,a,x,y,?_⟩
  filter_upwards [distance s f t₀ z] with n H
  intro k l U J D Y
  have V := F s.exceptional_mem.2 U
  have r := V.clear.slope l
  rw [mul_pow] at r
  have w := one_pos.trans_le m
  have Q : proximity c n*weights c n*‖dyn c n‖ ≤ Z*‖critical n c‖ := by
    unfold Z
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right Y
      (mul_nonneg (norm_nonneg (dyn c n)) (sq_nonneg α)),mul_le_mul_of_nonneg_left r w.le]
  obtain ⟨i,C⟩ := H V l D Q
  have o := proximity_pos s.exceptional_mem.2 n
  have P := (mul_le_mul_of_nonneg_left (weights_mono c (Nat.sub_le n i)) o.le).trans Y
  obtain ⟨h,u⟩ := G U J C (by
    change K*proximity c n*weights c (n-i) ≤ _
    linarith only [mul_le_mul_of_nonneg_left P g.le])
  exact ⟨i,h,C,u⟩
end Suffix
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
