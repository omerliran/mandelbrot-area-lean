module

public import MandelbrotArea.RimReturnPlaneResponseSmall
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
# Uniform control on every compact fraction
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

/-- The weighted constraint at the final time bounds all intermediate
positions on the disk being tested. -/
public theorem outer (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) :
    ∃ d > (0:ℝ), ∀ {k n : ℕ} {R : ℝ} {a : ℂ},
      Shielded c k B → ‖critical k c‖ < d → n ≤ k →
      0 < R → R ≤ proximity c k → weights c k*R ≤ L*‖critical k c‖^2 →
      a ∈ closedBall c (α*R) → ‖critical n a-critical n c‖ ≤ 6 := by
  obtain ⟨M,d,m,h,H⟩ := Still.outer s f b (T:=1) le_rfl u p v
  have g := one_pos.trans_le u
  let δ := min d (min (1/L) (1/(M+1)))
  have o : 0 < δ := by unfold δ; positivity
  refine ⟨δ,o,?_⟩
  intro k n R a U Y N y D W X
  have A := Y.trans_le (min_le_right ..)
  have Z := (lt_div_iff₀ g).mp (A.trans_le (min_le_left ..))
  have j := (lt_div_iff₀ (by positivity : 0 < M+1)).mp (A.trans_le (min_le_right ..))
  have K := (mem_closedBall.mp X).trans (mul_le_of_le_one_left y.le v.le)
  have I := (mul_le_mul_of_nonneg_left K (weights_pos c k).le).trans W
  have F := H U (Y.trans_le (min_le_left ..)) le_rfl (by rw [one_mul])
    ((mem_closedBall.mp X).trans (mul_le_mul_of_nonneg_left D p.le)) I
  have V : ‖critical k a‖ ≤ 4 := by
    linarith only [F,j,norm_sub_norm_le (critical k a) (critical k c)]
  have P : ‖a‖ ≤ 3 := by
    have C : ‖c‖ ≤ 2 := critical_bound s.exceptional_mem.1 0
    have J := (le_mul_of_one_le_left (norm_nonneg (critical k c)) u).trans_lt
      (by rwa [mul_comm] : L*‖critical k c‖ < 1)
    have E := (le_mul_of_one_le_left dist_nonneg (weights_one c k)).trans I
    rw [dist_eq_norm] at E
    linarith only [E,mul_le_mul_of_nonneg_left Z.le (norm_nonneg (critical k c)),C,
      norm_sub_norm_le a c,J]
  linarith only [norm_sub_le (critical n a) (critical n c),
    back a P N V,critical_bound s.exceptional_mem.1 n]

/-- Uniform absolute motion on every compact fraction of the parameter
disk. This time the weight constraint allows any fixed multiple. -/
public theorem uniform (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) :
    ∃ d > (0:ℝ), ∀ {k n : ℕ} {R : ℝ} {a : ℂ},
      Shielded c k B → ‖critical k c‖ < d → n ≤ k →
      0 < R → R ≤ proximity c k → weights c k*R ≤ L*‖critical k c‖^2 →
      a ∈ closedBall c (α*R) → ‖critical n a-critical n c‖ ≤ ε := by
  obtain ⟨β,l,w⟩ := exists_between v
  have h := p.trans l
  have q := one_pos.trans_le u
  obtain ⟨d,m,H⟩ := outer s f b u h w
  obtain ⟨δ,o,G⟩ := motion s b
  obtain ⟨η,g,F⟩ := Still.interpolate (div_pos p h) ((div_lt_one h).mpr l)
    (div_pos o q) (M:=6) (by norm_num) e
  obtain ⟨x,z,A⟩ := G η g
  refine ⟨min d x,lt_min m z,?_⟩
  intro k n R a U Y N y D W X
  rw [← mul_one ε]
  refine F (c:=c) (r:=1) (F:=fun a ↦ critical n a-critical n c) (mul_pos h y) zero_le_one
    ((critical_entire n).sub_const _) ?_ ?_ ?_
  · rw [mul_one]
    exact fun _ J ↦ H U (lt_min_iff.mp Y).1 N y D W J
  · intro v V
    rw [mul_one]
    apply le_of_lt
    apply A U (lt_min_iff.mp Y).2 N
    apply (mul_le_mul (weights_mono c N) (mem_closedBall.mp V)
      dist_nonneg (weights_pos c k).le).trans
    have P := mul_le_of_le_one_left y.le w.le
    have T := mul_le_mul_of_nonneg_left W (div_pos o q).le
    rw [← mul_assoc _ L,div_mul_cancel₀ _ q.ne'] at T
    linarith only [T,mul_le_mul_of_nonneg_left P
      (mul_pos (weights_pos c k) (div_pos o q)).le]
  rw [← mul_assoc,div_mul_cancel₀ _ h.ne']
  exact mem_closedBall.mp X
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
