module

public import MandelbrotArea.RimReturnPlaneMotionClear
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
# First exits with controlled suffix derivatives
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

/-- A first exit across a circle about the marked visit. -/
public structure Crossing (c : ℂ) (k i q n : ℕ) (r M θ : ℝ) (z y : ℂ) : Prop where
  first : dist z (critical i c) ≤ θ*‖critical k c‖
  second : dist ((quad c)^[q] z) (critical i c) ≤ θ*‖critical k c‖
  inside : ∀ j < n+1, dist ((quad c)^[j*q] z) (critical i c) < r*‖critical k c‖
  endpt : (quad c)^[(n+1)*q] z = y
  exit : r*‖critical k c‖ ≤ dist y (critical i c)
  outer : dist y (critical i c) ≤ (M+1)*r*‖critical k c‖

public lemma remaining_price {q : ℕ} (h : LocalStep c i q r R M ε)
    (x : ‖mulAt c z (m*q)‖ ≤ K) (g : n ≤ m)
    (f : ∀ j < n, dist ((quad c)^[j*q] z) (critical i c) ≤ R*r) :
    ‖mulAt c ((quad c)^[n*q] z) ((m-n)*q)‖ ≤ 16^n*K := by
  induction n with
  | zero => simpa using x
  | succ n ih =>
    have H := ih (by omega) (fun j l ↦ f j (by omega))
    rw [show m-n = m-(n+1)+1 by omega,Nat.add_mul,one_mul,add_comm] at H
    rw [Nat.succ_mul,add_comm (n*q),iterate_add_apply,pow_succ',mul_assoc]
    exact h.suffix (f n (by omega)) H

/-- The exit point is still precritical, with a bounded suffix
derivative. It is separated from zero by the choice of annulus. -/
public theorem first_exit {q : ℕ} (h : LocalStep c i q ‖critical k c‖ R M r)
    (u : r ≤ R) (v : θ < r) (p : 0 < K) (a : 1 ≤ M)
    (g : (M+1)*r*‖critical k c‖ < ‖critical i c‖)
    (s : critical k c ≠ 0)
    (t : (quad c)^[m*q] z = 0) (x : ‖mulAt c z (m*q)‖ ≤ K)
    (b : dist z (critical i c) ≤ θ*‖critical k c‖)
    (e : dist ((quad c)^[q] z) (critical i c) ≤ θ*‖critical k c‖)
    (r₀ : 0 < r) :
    ∃ n ≤ m, ∃ y : ℂ, Crossing c k i q n r M θ z y ∧
      n+1 < m ∧ (quad c)^[(m-(n+1))*q] y = 0 ∧
      ‖mulAt c y ((m-(n+1))*q)‖ ≤ 16^m*K := by
  have P := norm_pos_iff.mpr s
  have A := one_pos.trans_le a
  have B : ∃ j : ℕ, r*‖critical k c‖ ≤ dist ((quad c)^[j*q] z) (critical i c) := by
    refine ⟨m,?_⟩
    rw [t,dist_zero_left]
    linarith only [g,mul_pos (mul_pos A r₀) P]
  have H := Nat.find_spec B
  have Y := Nat.find_min' B (m:=m) (by
    rw [t,dist_zero_left]
    linarith only [g,mul_pos (mul_pos A r₀) P])
  have W : 0 < Nat.find B := by
    by_contra! N
    rw [Nat.eq_zero_of_le_zero N,zero_mul,iterate_zero_apply] at H
    exact (b.trans_lt (mul_lt_mul_of_pos_right v P)).not_ge H
  obtain ⟨n,N⟩ := Nat.exists_eq_succ_of_ne_zero W.ne'
  rw [N] at H Y
  have I (j : ℕ) (l : j < n+1) :
      dist ((quad c)^[j*q] z) (critical i c) < r*‖critical k c‖ :=
    lt_of_not_ge (Nat.find_min B (by rwa [N]))
  have V (j : ℕ) (l : j < n+1) :=
    (I j l).le.trans (mul_le_mul_of_nonneg_right u P.le)
  let y := (quad c)^[(n+1)*q] z
  have O : dist y (critical i c) ≤ (M+1)*r*‖critical k c‖ := by
    unfold y
    rw [Nat.succ_mul,add_comm (n*q),iterate_add_apply]
    apply (h.move _ (V n (by omega))).trans
    linarith only [mul_le_mul_of_nonneg_left (I n (by omega)).le A.le]
  have L : n+1 < m := by
    apply lt_of_le_of_ne Y
    intro J
    change n+1=m at J
    unfold y at O
    rw [J,t,dist_zero_left] at O
    exact g.not_ge O
  refine ⟨n,by omega,y,⟨b,e,I,rfl,H,O⟩,L,?_,?_⟩
  · unfold y
    rw [← iterate_add_apply,← Nat.add_mul,Nat.sub_add_cancel Y,t]
  apply (remaining_price h x Y V).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) Y) p.le

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
