module

public import MandelbrotArea.RimReturnPlaneMotionDisplace
public import MandelbrotArea.RimReturnPlaneMotionFiniteRun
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
# Transferring a segment to a nearby fixed target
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
/-- Replace an exit by a fixed nearby precritical target. The
loss in the first two positions is independent of the pass count. -/
public theorem replace_endpoint {q h : ℕ}
    (s : InfiniteReturns c) (g : Crossing c k i q n r M θ z y)
    (p : 0 < r) (f : 0 < q) (j : θ < r) (m : 1 ≤ M)
    (a : (M+2)*r ≤ R) (t : ‖critical i c‖ ≤ T*‖critical k c‖)
    (o : 0 < K) (v : LocalStep c i q ‖critical k c‖ R M r)
    (b : ∀ l ≤ n+1, dist ((quad c)^[l*q] (critical i c)) (critical i c) ≤ r/2*‖critical k c‖)
    (D : ∀ l < (n+1)*q, r/4*‖critical k c‖ ≤ dist (critical l c) y)
    (W : dist (w/critical k c) (y/critical k c) < r/64)
    (Y : ‖mulAt c w h‖ ≤ K) :
    ∃ Z : ℂ, Run c k q (n+1) h (T+R) (K*M^(n+1)) Z ∧
      (quad c)^[(n+1)*q] Z = w ∧ dist Z (critical i c) ≤ 2*θ*‖critical k c‖ ∧
      dist ((quad c)^[q] Z) (critical i c) ≤ 2*θ*‖critical k c‖ := by
  have U := norm_pos_iff.mpr (s.no_center k)
  have A := one_pos.trans_le m
  have L : 0 < n := by
    by_contra! N
    have J := g.exit
    rw [← g.endpt,Nat.eq_zero_of_le_zero N,zero_add,one_mul] at J
    exact (g.second.trans_lt (mul_lt_mul_of_pos_right j U)).not_ge J
  rw [scale_dist,div_lt_iff₀ U] at W
  have u : 8*dist w y < r*‖critical k c‖/4 := by
    linarith only [W,mul_pos p U]
  obtain ⟨G,V,P⟩ := Duration.lift (by positivity : 0 < r*‖critical k c‖/4)
    (Nat.mul_pos (Nat.succ_pos n) f) g.endpt (by rwa [← div_mul_eq_mul_div])
  have B := V.inv _ (mem_ball.mpr
    (show dist w y < r*‖critical k c‖/4 by linarith only [u,dist_nonneg (x:=w) (y:=y)]))
  have I (l : ℕ) (x : l < n+1) :
      dist ((quad c)^[l*q] (G w)) (critical i c) ≤
        2*dist ((quad c)^[l*q] z) (critical i c) := by
    rw [← P]
    exact shift_chain f V u g.exit (by rwa [← div_mul_eq_mul_div]) _ x
  refine ⟨G w,bounded_run v o m t ?_ (by rwa [B]),B,?_,?_⟩
  · intro l x
    rcases x.eq_or_lt with rfl|x
    · rw [B]
      apply le_trans _ (mul_le_mul_of_nonneg_right a U.le)
      linarith only [W,g.outer,dist_triangle w y (critical i c),mul_pos p U]
    apply (I _ x).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right a U.le)
    linarith only [g.inside l x,mul_pos (mul_pos A p) U]
  · have H := I 0 (Nat.succ_pos _)
    rw [zero_mul,iterate_zero_apply,iterate_zero_apply] at H
    linarith only [H,g.first]
  have H := I 1 (by omega)
  rw [one_mul] at H
  linarith only [H,g.second]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
