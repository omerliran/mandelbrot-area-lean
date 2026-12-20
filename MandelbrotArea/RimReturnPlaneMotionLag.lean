module

public import MandelbrotArea.RimReturnPlaneMotionInside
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
# Uniform expansion and a precritical landing along a repeated lag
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
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
/-- Uniform radii for the expanding return in the dynamical plane. -/
public theorem stretch_lag (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < δ) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ {c : ℂ} {k i j : ℕ} {ε : ℝ}, InfiniteReturns c →
      Shielded c k B → Revisit c k i j T η ε →
      1+2*δ ≤ ‖deriv ((quad c)^[j-i]) (critical i c)‖ →
      Stretch ((quad c)^[j-i]) (critical i c) (r*‖critical k c‖) (1+δ) M := by
  obtain ⟨d,q,H⟩ := univalent_lag b₀ t e
  have a := one_pos.trans_le t
  let C := 4*T/d
  have A : 0 < C := by unfold C; positivity
  refine ⟨δ/(48*C)*d,2*C,by positivity,by positivity,?_⟩
  intro c k i j ε s w z m
  obtain ⟨F,G⟩ := H s w z
  rw [mul_assoc]
  exact stretch_of_injective (mul_pos q (norm_pos_iff.mpr (s.no_center _))) p m
    ((le_div_iff₀' q).mpr G) ((iterate_entire c _).mono (subset_univ _)) F

public theorem land_fixed (s : InfiniteReturns c) (z : Revisit c k i j T η ε)
    (H : Stretch ((quad c)^[j-i]) (critical i c) (r*‖critical k c‖) (1+δ) M)
    (p : 0 < ρ) (h : 16*ρ ≤ r) (e : 0 < θ)
    (a : dist o (Moment.point c k i) ≤ ρ)
    (v : ε ≤ ρ) (y : ε ≤ δ*ρ) (u : ε ≤ δ*θ)
    (l : Landing c (critical k c) (m*(j-i)) o K) (k₀ : 0 < K)
    (g : ρ+K ≤ θ*(1+δ)^m) :
    ∃ w, (quad c)^[m*(j-i)] w = 0 ∧ dist w (critical i c) ≤ 2*θ*‖critical k c‖ ∧
      ‖deriv ((quad c)^[m*(j-i)]) w‖ ≤ K*M^m := by
  have P := norm_pos_iff.mpr (s.no_center k)
  have F := scale_dist (critical k c) (critical k c*o) (critical i c)
  rw [mul_div_cancel_left₀ _ (s.no_center _)] at F
  rw [Moment.point,F,div_le_iff₀ P] at a
  have Z := z.gap
  rw [Moment.point,Moment.point,scale_dist,div_le_iff₀ P] at Z
  have E : (quad c)^[j-i] (critical i c) = critical j c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel z.first.le,← critical_eq]
  apply bring_inside (s.no_center _) H p h e a _ _ _ l k₀ g
  · rw [E]
    exact Z.trans (mul_le_mul_of_nonneg_right v P.le)
  · rw [E]
    linarith only [Z,mul_le_mul_of_nonneg_right y P.le]
  · rw [E]
    linarith only [Z,mul_le_mul_of_nonneg_right u P.le]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
