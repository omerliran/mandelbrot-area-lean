module

public import MandelbrotArea.RimReturnPlaneLinearDisk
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
# Relative control on all earlier images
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
namespace Linear

/-- Omitting zero on a large univalent disk bounds the derivative
in units of the value. -/
public lemma relative_scale (x : InjOn ((quad c)^[n]) (ball c R))
    (y : ∀ z ∈ zeros c n, R < dist z c) :
    R*‖dyn c n‖ ≤ 4*‖critical n c‖ := by
  have K := koebe_quarter' ((iterate_entire c n).mono (subset_univ _)) x
  rw [← critical_eq,(state c c n).2.deriv] at K
  by_contra! e
  obtain ⟨z,h,H⟩ := K (show (0:ℂ) ∈ ball (critical n c) (R*‖dyn c n‖/4) by
    rw [mem_ball,dist_zero_left]
    linarith only [e])
  exact (y z ⟨n,le_rfl,H⟩).not_ge (mem_ball.mp h).le

/-- Relative motion on an arbitrarily prescribed weighted disk,
and avoidance of a second prescribed band at the same time. -/
public theorem relative (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (v : 1 ≤ L) (T : ℝ) (e : 0 < ε) (N : ℕ) :
    ∃ A η d : ℝ, 1 ≤ A ∧ 0 < η ∧ 0 < d ∧ ∀ {k h : ℕ}, Shielded c k B →
      ‖critical k c‖ < d → Absent c k h A η →
      ∀ n ≤ N*(h+1), T*‖critical k c‖ < ‖critical n c‖ ∧
        ∀ a x : ℂ, dist x c+weights c n*dist a c ≤ L*‖critical k c‖^2 →
          ‖(quad a)^[n] x-critical n c‖ ≤ ε*‖critical n c‖ := by
  let M := max (max (16*(512*L)) (48*L/ε)) (scaleCost*T^2)
  have a : 16*(512*L) ≤ M := (le_max_left ..).trans (le_max_left ..)
  have j : 48*L/ε ≤ M := (le_max_right ..).trans (le_max_left ..)
  have m : scaleCost*T^2 ≤ M := le_max_right ..
  obtain ⟨A,η,d,u,p,q,G⟩ := through s f b (show 1 ≤ M by linarith only [a,v]) N
  refine ⟨A,η,d,u,p,q,?_⟩
  intro k h U Y Z n l
  have F := G U Y Z n l
  have w := norm_pos_iff.mpr (s.no_center k)
  have V := one_pos.trans_le v
  constructor
  · by_contra! J
    obtain ⟨z,H,D⟩ := first_root s.exceptional_mem.2 n
    apply (F.2 z H).not_ge
    refine D.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) J 2)
      (zero_le_one.trans Span.scale_one)).trans ?_)
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right m (sq_nonneg _)
  intro o x D
  have Q := orbit_bound s (show 0 < 512*L*‖critical k c‖^2 by positivity)
    (fun i z ↦ (G U Y Z i (z.trans l)).1.mono (ball_subset_ball (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right a (sq_nonneg _))))
    (show dist x c+weights c n*dist o c ≤ 512*L*‖critical k c‖^2/512 by linarith only [D])
  refine Q.trans ?_
  rw [div_le_iff₀ e] at j
  linarith only [mul_le_mul_of_nonneg_right D (norm_nonneg (dyn c n)),
    mul_le_mul_of_nonneg_right j (show 0 ≤ ‖critical k c‖^2*‖dyn c n‖ by positivity),
    mul_le_mul_of_nonneg_left (relative_scale F.1 F.2) e.le]
end Linear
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
