module

public import MandelbrotArea.RimReturnPlaneDuoShrink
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
# A sharp lower comparison of two close dynamical derivatives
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

public lemma branch (l : i ≤ j)
    (u : InjOn ((quad c)^[i]) (ball c R)) (v : InjOn ((quad c)^[j]) (ball c R)) :
    InjOn ((quad c)^[j-i]) (ball (critical i c) (R*‖dyn c i‖/4)) := by
  have K := koebe_quarter' ((iterate_entire c i).mono (subset_univ _)) u
  rw [← critical_eq,(state c c i).2.deriv] at K
  intro x g y h e
  obtain ⟨a,m,rfl⟩ := K g
  obtain ⟨b,n,rfl⟩ := K h
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel l] at e
  rw [v m n e]

public theorem sharp_compare (s : c ∉ attracting) (p : 0 < R) (l : i ≤ j)
    (u : InjOn ((quad c)^[i]) (ball c R)) (v : InjOn ((quad c)^[j]) (ball c R))
    (q : 0 < t) (b : t < 1)
    (e : dist (critical j c) (critical i c) ≤ t^2*(R*‖dyn c i‖/4)) :
    (1-t)^3*‖dyn c i‖ ≤ ‖dyn c j‖ := by
  have z : 0 < ‖dyn c i‖ := norm_pos_iff.mpr (no_short_of_out s i).nonzero
  have w : (quad c)^[j-i] (critical i c) = critical j c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq]
  have F := derivative_floor s (by positivity) q b (branch l u v) (by rw [w]; exact e)
  have h := congrArg norm (dyn_add c i (j-i))
  rw [Nat.sub_add_cancel l,norm_mul] at h
  exact (mul_le_mul_of_nonneg_right F z.le).trans_eq h.symm

/-- A strong first visit permits a relative error, independent of both indices. -/
public theorem monotone (Ω : Source c k r R A B δ) (a : 1 ≤ T)
    (l : i ≤ j) (m : j ≤ k) (h : ‖Moment.point c k i‖ ≤ T)
    (g : η ≤ ‖dyn c (i+1)‖) (q : 0 < t) (b : t < 1)
    (e : dist (Moment.point c k j) (Moment.point c k i) ≤ t^2*η/(8*T*A)) :
    (1-t)^3*‖dyn c i‖ ≤ ‖dyn c j‖ := by
  have p := Ω.pos
  have y := one_pos.trans_le a
  have z := one_pos.trans_le Ω.norm
  apply sharp_compare Ω.returns.exceptional_mem.2 Ω.clear.pos l
    (Ω.injective (l.trans m)) (Ω.injective m) q b
  rw [Moment.point,Moment.point,scale_dist,Ω.final,div_le_iff₀ p,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity : 0 < 8*T*A)] at e
  rw [Moment.point,norm_div,Ω.final,div_le_iff₀ p] at h
  rw [Rescaling.critical_step] at g
  have d : η ≤ 2*(T*r)*‖dyn c i‖ :=
    g.trans (mul_le_mul_of_nonneg_right (by linarith only [h]) (norm_nonneg _))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 8*T*A)
  have H : A*R=r^2 := Ω.scale
  linarith only [e,mul_le_mul_of_nonneg_left d (show 0 ≤ t^2*r by positivity),
    congrArg (fun x ↦ t^2*T*x*‖dyn c i‖) H]

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
