module

public import MandelbrotArea.RimReturnPlaneDuoAdvance
public import MandelbrotArea.RimReturnGapVisitCompare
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
# Uniform strength and count of all subsequent close returns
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

/-- A lower bound at one visit bounds the strength of every later
visit in a uniform neighborhood, even right at the horizon. -/
public lemma subsequent (Ω : Source c k r R A B δ) (t : 1 ≤ T)
    (l : i < n) (h : n ≤ k) (g : η ≤ ‖dyn c (i+1)‖)
    (p : ‖Moment.point c k i‖ ≤ T)
    (z : dist (Moment.point c k n) (Moment.point c k i) ≤ η/(128*T*A)) :
    η/(16*T*A) ≤ ‖dyn c (n+1)‖ := by
  have a := one_pos.trans_le Ω.norm
  have y := one_pos.trans_le t
  have o := Ω.pos
  have u := Ω.clear.pos
  rw [Rescaling.critical_step] at g ⊢
  rw [Moment.point,norm_div,Ω.final,div_le_iff₀ o] at p
  rw [Moment.point,Moment.point,scale_dist,Ω.final,div_le_iff₀ o,dist_comm,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 128*T*A)] at z
  have C := Gap.ContactsAtScale.compare Ω.returns.exceptional_mem.2 u
    (Ω.injective (l.le.trans h)) (Ω.injective h) l
  have G : η ≤ 2*(T*r)*‖dyn c i‖ :=
    g.trans (mul_le_mul_of_nonneg_right (by linarith only [p]) (norm_nonneg _))
  have E : r*‖dyn c n‖ ≤ A*‖critical n c‖*‖dyn c n‖ :=
    mul_le_mul_of_nonneg_right (Ω.earlier n h) (norm_nonneg _)
  rw [div_le_iff₀ (by positivity : 0 < 16*T*A)]
  apply le_of_mul_le_mul_right _ (show 0 < r^2 by positivity)
  have y₀ := mul_le_mul_of_nonneg_left C (show 0 ≤ 2*T*A*r by positivity)
  have c₀ : A*R*r*‖dyn c i‖ = r^2*r*‖dyn c i‖ := by rw [Ω.scale]
  have d₀ : A*R*r*‖dyn c n‖ = r^2*r*‖dyn c n‖ := by rw [Ω.scale]
  linarith only [y₀,mul_le_mul_of_nonneg_right z o.le,
    mul_le_mul_of_nonneg_right G (sq_nonneg r),mul_le_mul_of_nonneg_left E
      (show 0 ≤ T*r^2 by positivity),congrArg (fun v ↦ T*v) c₀,congrArg (fun v ↦ T*v) d₀]

public theorem subsequent_count (b : 1 ≤ B) (t : 1 ≤ T) (a : 1 ≤ A) (e : 0 < η) :
    ∃ N : ℕ, ∀ {c : ℂ} {i k : ℕ} {r R δ : ℝ} {I : Finset ℕ},
    Source c k r R A B δ → η ≤ ‖dyn c (i+1)‖ → ‖Moment.point c k i‖ ≤ T →
    (∀ n ∈ I, i < n ∧ n ≤ k ∧
      dist (Moment.point c k n) (Moment.point c k i) ≤ min 1 (η/(128*T*A))) →
    I.card ≤ N := by
  have u := one_pos.trans_le t
  have o := one_pos.trans_le a
  obtain ⟨N,Q⟩ := Sweep.count b (show 1 ≤ T+1 by linarith)
    (show 0 < η/(16*T*A) by positivity)
  refine ⟨N,?_⟩
  intro c i k r R δ I Ω g p H
  refine Q Ω.returns Ω.shield ?_
  intro n z
  obtain ⟨l,h,m⟩ := H n z
  refine ⟨h,?_,subsequent Ω t l h g p (m.trans (min_le_right _ _))⟩
  have w := post_size (mem_visits.mpr ⟨h,m⟩) p (min_le_left _ _)
  rwa [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (Ω.returns.no_center k))] at w

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
