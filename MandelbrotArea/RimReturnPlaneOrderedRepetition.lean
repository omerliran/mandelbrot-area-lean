module

public import MandelbrotArea.RimReturnPlaneOrderedConcatenation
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
# Repeating a close return on a smaller disk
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

/-- One step of backward iteration. The factor K is dimensionless. -/
public lemma backward_step (h : 0 < d) (a : d ≤ R)
    (b : R + 16*(‖x‖+R) ≤ K*R) (l : Lift c g y n (250*R))
    (j : y ∈ closedBall x d) (v : g y ∈ closedBall x d)
    (m : w ∈ closedBall x d) : g w ∈ closedBall x (d*K) := by
  have q : dist w y ≤ 2*d :=
    by linarith only [mem_closedBall.mp j,mem_closedBall.mp m,dist_triangle_right w y x]
  have r : ‖g y‖ ≤ ‖x‖+R := by
    have Y := dist_triangle (g y) x 0
    rw [dist_zero_right,dist_zero_right] at Y
    linarith only [mem_closedBall.mp v,Y,a]
  have V := l.motion (z:=w) (by linarith only [h,a,q])
  have B := mul_le_mul q r (norm_nonneg _) (by positivity)
  have P := h.trans_le a
  have T : dist (g w) (g y) * R ≤ 16*d*(‖x‖+R) := by
    linarith only [V,B,mul_nonneg (dist_nonneg (x:=g w) (y:=g y)) P.le]
  apply mem_closedBall.mpr
  apply le_of_mul_le_mul_right _ P
  have u := mul_le_mul_of_nonneg_right (dist_triangle (g w) (g y) x) P.le
  linarith only [u,T,mul_le_mul_of_nonneg_left b h.le,
    mul_le_mul_of_nonneg_right (mem_closedBall.mp v) P.le]

/-- A short return can be repeated any prescribed finite number of times
by reducing the initial displacement, with no change in the count scale. -/
public theorem backward_run (a : 0 < r) (b : 1024*r ≤ R) (e : r*‖x‖ ≤ R^2)
    (t : 1 ≤ K) (q : R + 16*(‖x‖+R) ≤ K*R) (h : 0 < d) (i : d*K^k ≤ r/2)
    (l : Lift c g y n (250*R)) (j : y ∈ closedBall x d) (v : g y ∈ closedBall x d)
    (p : Avoid c u (g y) n A) (f : (prior c y (g y) n R).card ≤ N) :
    ∃ w ∈ closedBall x (d*K^k), (quad c)^[k*n] w = y ∧
      Avoid c u w (k*n) (A/2) ∧ (prior c y w (k*n) r).card ≤ k*(N+1) := by
  induction k with
  | zero =>
    refine ⟨y,by simpa using j,by simp,fun _ u ↦ False.elim (by omega),?_⟩
    simp [prior]
  | succ k ih =>
    have G := one_le_pow₀ t (n:=k)
    have D : d ≤ d*K^k := le_mul_of_one_le_right h.le G
    have Y : d*K^k ≤ r/2 := le_trans (le_mul_of_one_le_right (h.le.trans D) t)
      (by rwa [mul_assoc,← pow_succ])
    obtain ⟨w,U,W,Q,S⟩ := ih Y
    have H := closedBall_subset_closedBall (x:=x) D
    obtain ⟨E,J,F⟩ := turn a b e l (closedBall_subset_closedBall (D.trans Y) j)
      (closedBall_subset_closedBall (Y.trans (half_le_self a.le)) U) p f
    obtain ⟨T,P⟩ := join_prior E J Q F S
    rw [Nat.succ_mul,Nat.add_comm (k*n),Nat.succ_mul,Nat.add_comm (k*(N+1))]
    refine ⟨g w,?_,by rw [Nat.add_comm,iterate_add_apply,E,W],T,P⟩
    rw [pow_succ,← mul_assoc]
    exact backward_step (h.trans_le D) (by linarith only [a,b,Y]) q l (H j) (H v) U

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
