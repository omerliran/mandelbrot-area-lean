module

public import MandelbrotArea.SurgeryFlightPressureAngle
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A zero of the even part at the inverse image of the origin
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}

/-- The two inverse signs are tested against the same transported value.
Here `G` is the inverse branch expressed in the square of the source
coordinate. -/
@[expose] public def Direct (G H : ℂ → ℂ) (v : ℂ) (V : Set ℂ) : Prop :=
  ∀ y ∈ V, ∀ z : ℂ, z^2 = G y →
    deficit ((deriv G y)^2 * H z) (4*G y*v^2*H (v*y)) = 0

/-- Local equality in the transport triangle inequality on any open part
of the inverse chart forces a zero of the limiting regular form at the
origin, and a zero of its even part at the other marked point. -/
public theorem root {v₀ : ℂ} (b : IsPreconnected D) (o : 0 ∈ D) (p : x ∈ D) (v : G x = 0)
    (u : IsOpen V₀) (s : V₀ ⊆ D)
    (g : AnalyticOnNhd ℂ G D) (m : ∀ y ∈ D, deriv G y ≠ 0)
    (h : AnalyticOnNhd ℂ H univ) (e : AnalyticOnNhd ℂ E₀ univ)
    (w : ∀ z, H z + H (-z) = E₀ (z^2))
    (l : ∃ y ∈ V₀, ∃ z : ℂ, z^2 = G y ∧ H z ≠ 0) (a : Direct G H v₀ V₀) :
    H 0 = 0 ∧ E₀ (G 0) = 0 ∧ ∃ t, E₀ t ≠ 0 := by
  let F := fun y ↦ (deriv G y)^2 * E₀ (G y)
  let Q := fun y ↦ 2*(4*G y*v₀^2*H (v₀*y))
  have f : AnalyticOnNhd ℂ F D :=
    fun y q ↦ ((g.deriv y q).pow _).mul ((e _ (mem_univ _)).comp (g y q))
  have j : AnalyticOnNhd ℂ Q D :=
    fun y q ↦ analyticAt_const.mul (((analyticAt_const.mul (g y q)).mul analyticAt_const).mul
      ((h _ (mem_univ _)).comp (analyticAt_const.mul analyticAt_id)))
  have W (y z : ℂ) (r : z^2 = G y) :
      (deriv G y)^2 * H z + (deriv G y)^2 * H (-z) = F y := by
    rw [← mul_add,w,r]
  have P : ∃ y ∈ V₀, F y ≠ 0 := by
    obtain ⟨y,t,z,r,n⟩ := l
    refine ⟨y,t,?_⟩
    rw [← W y z r]
    exact sum_ne (a _ t z r) (a _ t (-z) (by rw [neg_sq,r]))
      (mul_ne_zero (pow_ne_zero _ (m _ (s t))) n)
  obtain ⟨c,k,K⟩ := proportional b u s f j P (by
    intro y t
    obtain ⟨z,r⟩ := IsAlgClosed.exists_pow_nat_eq (G y) (by decide : 0 < (2:ℕ))
    rw [← W y z r]
    exact FlightPressure.add (a _ t z r) (a _ t (-z) (by rw [neg_sq,r])))
  have Y (y) (t : y ∈ D) (e : Q y = 0) : E₀ (G y) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp ((K y t).symm.trans e)).resolve_left k)).resolve_left
      (pow_ne_zero _ (m y t))
  have X : H 0 = 0 := by
    have V := Y x p (by simp [Q,v])
    rw [v] at V
    have z := w 0
    rw [neg_zero,zero_pow (by decide),V] at z
    linear_combination z/2
  obtain ⟨y,_,t⟩ := P
  exact ⟨X,Y 0 o (by simp [Q,X]),G y,right_ne_zero_of_mul t⟩

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
