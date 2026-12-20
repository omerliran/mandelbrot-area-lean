module

public import MandelbrotArea.RimReturnPlaneOrderedCommon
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
# Transferring derivative and clearance bounds to critical iterates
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
open Continuation

public lemma transfer_visit (s : InfiniteReturns c) (p : 0 < R)
    (h : Lift c g y m (250*R)) (a : critical j c ∈ ball y R)
    (q : m ≤ j) (v : g (critical j c) = critical (j-m) c)
    (B₀ : g y ∈ ball y (1024*R))
    (e : ‖deriv ((quad c)^[m]) (g y)‖ < 4)
    (f : Avoid c u (g y) m α) :
    dist (critical (j-m) c) y < 1100*R ∧
    ‖dyn c j‖/8 < ‖dyn c (j-m)‖ ∧ ‖dyn c (j-m)‖ < 48*‖dyn c j‖ ∧
    ∀ l, j-m ≤ l → l < j → α/2*‖u‖ ≤ ‖critical l c‖ := by
  obtain ⟨_,d,k⟩ := derivative_band s p h (mem_ball.mp B₀).le e
  have w := mem_ball.mp a
  obtain ⟨l,t⟩ := physical_growth h.ana h.inj (z:=critical j c) (by linarith)
  have X := recenter (z:=critical j c) h (show 0 < 100*R by positivity) (by linarith)
  have Y := (physical_growth X.ana X.inj (z:=y) (by rw [dist_comm];linarith)).2
  have J := norm_pos_iff.mpr (s.nonzero j)
  have Z : ‖dyn c (j-m)‖ = ‖deriv g (critical j c)‖ * ‖dyn c j‖ := by
    have C := h.chain (y:=critical j c) (mem_ball.mpr (by linarith))
    rw [v] at C
    have F := congrArg norm (dyn_add c (j-m) m)
    rw [Nat.add_sub_of_le q,norm_mul] at F
    conv_rhs => rw [F,← mul_assoc,mul_comm _ ‖deriv ((quad c)^[m]) (critical (j-m) c)‖,C,one_mul]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← v]
    linarith only [l,w,p,mem_ball.mp B₀,dist_triangle (g (critical j c)) (g y) y,
      mul_le_mul_of_nonneg_left k.le (by positivity : 0 ≤ 2*dist (critical j c) y)]
  · rw [Z]
    linarith only [mul_lt_mul_of_pos_right (d.trans_le Y) J]
  · rw [Z]
    exact mul_lt_mul_of_pos_right (by linarith only [k,t]) J
  intro l h₀ j₀
  have H := avoid_near h f (z:=critical j c) (by linarith)
  rw [v] at H
  have W := H (l-(j-m)) (by omega)
  rwa [critical_eq,← iterate_add_apply,Nat.sub_add_cancel h₀,← critical_eq] at W

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
