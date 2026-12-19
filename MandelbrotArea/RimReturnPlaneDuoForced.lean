module

public import MandelbrotArea.RimReturnPlaneDuoBeyond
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
# A forced increase of precritical depth at every strong revisit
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
namespace Duo
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

public lemma bounded_shift (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (m : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c : ℂ} {k i j : ℕ} {ε : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε →
      0 < ε → ε ≤ d → ‖critical (k+m*(j-i)) c‖ ≤ 2*‖critical k c‖ := by
  obtain ⟨A,v,F⟩ := FlightWindow.source b
  let w := η/(16*T*A)
  have a := one_pos.trans_le v
  have f := one_pos.trans_le t
  have y : 0 < w := by unfold w;positivity
  let L := 1+8*T/w
  have u : 0 < L := by unfold L; positivity
  refine ⟨w/(16*L^m),by positivity,?_⟩
  intro c k i j ε s h z p g
  have P := norm_pos_iff.mpr (s.no_center k)
  rw [le_div_iff₀ (by positivity : 0 < 16*L^m)] at g
  have D : 16*(L^m*ε) ≤ w := by linarith only [g]
  have J := shifted (F s h (norm_nonneg _)) t y le_rfl z p D
    (z.first.le.trans z.last) le_rfl
  have M : 16*(L^m*ε/w) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ y,one_mul];exact D
  have N : ‖Moment.point c k k‖ = 1 := by
    rw [Moment.point,norm_div,div_self P.ne']
  rw [N,mul_one] at J
  have H := dist_triangle (Moment.point c k (k+m*(j-i))) (Moment.point c k k) 0
  rw [dist_zero_right,dist_zero_right,N] at H
  have I : ‖Moment.point c k (k+m*(j-i))‖ ≤ 2 := by
    unfold L at M
    linarith only [J,M,H]
  rwa [Moment.point,norm_div,div_le_iff₀ P] at I

/-- At each prescribed relative depth, some precritical point is reached
within a bounded number of extra lags, for every sufficiently close revisit. -/
public theorem forced_depth (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (l : B ≤ A) :
    ∃ d : ℝ, ∃ N : ℕ, 0 < d ∧ ∀ {c : ℂ} {k i j : ℕ} {ε : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε →
      0 < ε → ε ≤ d → After c k A (k+N*(j-i)) := by
  obtain ⟨d,N,p,F⟩ := short_shallow (b.trans l) (by norm_num : (1:ℝ) ≤ 2) t e
  obtain ⟨r,q,H⟩ := bounded_shift b t e N
  refine ⟨min d r,N,lt_min p q,?_⟩
  intro c k i j ε s h z u w
  rcases split_time h l (k+N*(j-i)) with v|v
  · have J := F s z u (w.trans (min_le_left _ _)) (Nat.le_add_right _ _) v
      (H s h z u (w.trans (min_le_right _ _)))
    exact (Nat.add_le_add_right (z.first.le.trans z.last) _).not_gt J |>.elim
  exact v

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
