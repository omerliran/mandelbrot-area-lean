module

public import MandelbrotArea.RimReturnPlaneDuoPattern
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
# Propagation of a close return to every later bounded visit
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

/-- Lift any point close to a strong visit back to the small source disk. -/
public theorem lift_point (t : 1 ≤ T) (a : 1 ≤ A)
    (v : 0 < ν) (w : 16*ν ≤ 1) (Ω : Source c k r R A B δ) (l : j ≤ k)
    (g : η ≤ ‖dyn c (j+1)‖) (h : ‖Moment.point c k j‖ ≤ T) {z₀ : ℂ}
    (z : dist z₀ (critical j c)/r ≤ ν*η/(16*T*A)) :
    ∃ x ∈ ball c (ν*R), (quad c)^[j] x = z₀ := by
  have u := one_pos.trans_le t
  have y := one_pos.trans_le a
  let γ := ν*η/(16*T*A)
  have Y := Ω.clear.pos
  have Q := Ω.pos
  rw [Moment.point,norm_div,Ω.final,div_le_iff₀ Q] at h
  rw [div_le_iff₀ Q] at z
  have Z : ball c (ν*R) ⊆ ball c R := ball_subset_ball
    (by linarith only [mul_le_mul_of_nonneg_right w Y.le,Y])
  have X : z₀ ∈ ball ((quad c)^[j] c) (ν*R*‖deriv ((quad c)^[j]) c‖/4) := by
    rw [mem_ball,← critical_eq,(state _ _ _).2.deriv]
    change _ < ν*R*‖dyn c j‖/4
    have q : η ≤ 2*(T*r)*‖dyn c j‖ := by
      rw [Rescaling.critical_step] at g
      linarith only [g,mul_le_mul_of_nonneg_right h (norm_nonneg (dyn c j))]
    have f₀ : γ*r ≤ ν*R*‖dyn c j‖/8 := by
      unfold γ
      field_simp
      have L := mul_le_mul_of_nonneg_right q Q.le
      rw [show 2*(T*r)*‖dyn c j‖*r = 2*T*(A*R)*‖dyn c j‖ by rw [Ω.scale]; ring] at L
      linarith only [L]
    have O := norm_pos_iff.mpr (Ω.returns.nonzero j)
    exact z.trans_lt (f₀.trans_lt (by linarith only [show 0 < ν*R*‖dyn c j‖ by positivity]))
  exact koebe_quarter' ((iterate_entire c _).mono (subset_univ _))
    ((Ω.injective l).mono Z) X

/-- The input visit i can be later than the horizon. The output error is
relative to the orbit value at n, with no restriction on its modulus. -/
public theorem relative_shift (t : 1 ≤ T) (a : 1 ≤ A)
    (v : 0 < ν) (w : 16*ν ≤ 1) (Ω : Source c k r R A B δ) (m : j ≤ n) (l : n ≤ k)
    (g : η ≤ ‖dyn c (j+1)‖) (h : ‖Moment.point c k j‖ ≤ T)
    (z : dist (Moment.point c k i) (Moment.point c k j) ≤ ν*η/(16*T*A)) :
    dist (Moment.point c k (n-j+i)) (Moment.point c k n) ≤ 8*ν*‖Moment.point c k n‖ := by
  have Y := Ω.clear.pos
  have Q := Ω.pos
  rw [Moment.point,Moment.point,scale_dist,Ω.final] at z
  obtain ⟨x,U,E⟩ := lift_point t a v w Ω (m.trans l) g h z
  have G := (physical_growth ((iterate_entire c _).mono (subset_univ _))
    (Ω.injective l) (z:=x) (by
      linarith only [mem_ball.mp U,mul_le_mul_of_nonneg_right w Y.le,Y])).1
  rw [← critical_eq,(state _ _ _).2.deriv] at G
  change dist ((quad c)^[n] x) _ ≤ 2*dist x c*‖dyn c n‖ at G
  have Eq : critical (n-j+i) c = (quad c)^[n] x := by
    rw [critical_eq,iterate_add_apply,← critical_eq,← E,← iterate_add_apply,
      Nat.sub_add_cancel m]
  rw [Moment.point,Moment.point,scale_dist,Ω.final,norm_div,Ω.final,← mul_div_assoc,Eq]
  have C : R*‖dyn c n‖ ≤ 4*‖critical n c‖ := Ω.clear.slope l
  apply div_le_div_of_nonneg_right _ Q.le
  linarith only [G,mul_le_mul_of_nonneg_right (mem_ball.mp U).le (norm_nonneg (dyn c n)),
    mul_le_mul_of_nonneg_left C v.le]

/-- A strong normalized visit has a uniformly large image of the source disk.
Every earlier point close to it shadows all later bounded visits through k. -/
public theorem follows (t : 1 ≤ T) (a : 1 ≤ A) (e : 0 < η) (p : 0 < α) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {c : ℂ} {k i j n : ℕ} {r R B δ : ℝ},
      Source c k r R A B δ → j ≤ n → n ≤ k → η ≤ ‖dyn c (j+1)‖ →
      ‖Moment.point c k j‖ ≤ T → ‖Moment.point c k n‖ ≤ T →
      dist (Moment.point c k i) (Moment.point c k j) ≤ γ →
      dist (Moment.point c k (n-j+i)) (Moment.point c k n) < α := by
  have u := one_pos.trans_le t
  have y := one_pos.trans_le a
  let ν := min (1/16) (α/(16*T))
  have v : 0 < ν := by unfold ν; positivity
  have w : 16*ν ≤ 1 := by linarith only [show ν ≤ 1/16 from min_le_left _ _]
  have b : 16*ν*T ≤ α := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 16*T)).mp
      (show ν ≤ α/(16*T) from min_le_right _ _)]
  let γ := ν*η/(16*T*A)
  refine ⟨γ,by unfold γ; positivity,?_⟩
  intro c k i j n r R B δ Ω m l g h f z
  have U := relative_shift t a v w Ω m l g h z
  exact U.trans_lt (by
    linarith only [b,mul_le_mul_of_nonneg_left f v.le,p])

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
