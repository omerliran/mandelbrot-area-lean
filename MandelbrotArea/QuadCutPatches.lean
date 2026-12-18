module

public import MandelbrotArea.QuadTransferLocal
public import MandelbrotArea.PushMoment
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

/-!
# Matched neighborhoods along a univalent orbit segment
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
namespace Cutoff

/-- Each patch is a forward image of the same closed disk. -/
@[expose] public def patch (c : ℂ) (i : ℕ) (r : ℝ) :=
  (quad c)^[i] '' closedBall c (r^2)

/-- The terminal double pole pulled back by the remaining iterate. -/
@[expose] public def principal (c : ℂ) (n i : ℕ) (r : ℝ) :=
  (patch c i r).indicator (fun z ↦
    (deriv ((quad c)^[n-i]) z / ((quad c)^[n-i] z - critical n c))^2)

@[expose] public def start (c : ℂ) (n : ℕ) (r : ℝ) (z : ℂ) :=
  2*z^2*principal c n 0 r (quad c z)

public structure Tube (c : ℂ) (n : ℕ) (r R B : ℝ) : Prop where
  land : DeepLanding c n R B
  pos : 0 < r
  room : 6*r^2 ≤ R

public lemma compact (c : ℂ) (i : ℕ) (r : ℝ) : IsCompact (patch c i r) :=
  (isCompact_closedBall _ _).image (continuous_iff_continuousAt.mpr
    fun z ↦ (iterate_entire c i z (mem_univ _)).continuousAt)

public lemma initial (c : ℂ) (r : ℝ) :
    patch c 0 r = closedBall c (r^2) := by simp [patch]

public lemma next (c : ℂ) (i : ℕ) (r : ℝ) :
    patch c (i+1) r = quad c '' patch c i r := by
  rw [patch,iterate_succ',patch,image_comp]

public lemma terminal (c : ℂ) (n : ℕ) (r : ℝ) :
    principal c n n r = (patch c n r).indicator (fun z ↦ 1/(z-critical n c)^2) := by
  simp [principal]

namespace Tube
variable (h : Tube c n r R B)
include h

public lemma inj (l : i ≤ n) : InjOn ((quad c)^[i]) (closedBall c (r^2)) :=
  (h.land.injective l).mono (closedBall_subset_ball (by linarith only [h.room,h.land.radius]))

public lemma avoids (l : i < n) (m : z ∈ patch c i r) : 500*B ≤ ‖z‖ := by
  obtain ⟨y,v,rfl⟩ := m
  exact h.land.prior l (closedBall_subset_closedBall (by linarith only [h.room,sq_nonneg r]) v)

omit h in
public lemma suffix_to (h₀ : Tube c q r R B) (en : n ≤ q) (l : i ≤ n) : InjOn ((quad c)^[n-i]) (patch c i r) := by
  rintro _ ⟨x,v,rfl⟩ _ ⟨y,w,rfl⟩ e
  have m := congrArg ((quad c)^[i]) (h₀.inj en v w (by
    rwa [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel l] at e))
  exact m

public lemma suffix (l : i ≤ n) : InjOn ((quad c)^[n-i]) (patch c i r) :=
  h.suffix_to le_rfl l

public lemma disjoint (l : i < n) (m : z ∈ patch c i r) : -z ∉ patch c i r := by
  intro v
  have j : (quad c)^[n-i] z = (quad c)^[n-i] (-z) := by
    rw [show n-i = n-(i+1)+1 by omega,iterate_succ_apply,iterate_succ_apply,
      show quad c (-z) = quad c z by rw [quad,quad,neg_sq]]
  have e := h.suffix l.le m v j
  have w : z = 0 := by linear_combination e/2
  have y := h.avoids l m
  rw [w,norm_zero] at y
  linarith only [h.land.width,y]

end Tube

end Cutoff

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
