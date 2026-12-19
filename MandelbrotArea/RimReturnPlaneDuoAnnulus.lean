module

public import MandelbrotArea.RimReturnPlaneDuoEscape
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
# Controlled departure from a neighborhood of any strong visit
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

/-- First departure at any specified radius. The exit occurs in a controlled
annulus, even if the lag orbit is followed far beyond the shielded prefix. -/
public theorem annulus (Ω : Source c k r R A B δ) (a : 1 ≤ T) (e : 0 < η)
    (s : Revisit c k i j T η ε) (p : 0 < d) (v : d ≤ η/(256*T*A)) :
    ∃ m : ℕ, (∀ w < m, dist (Moment.point c k (i+w*(j-i))) (Moment.point c k i) ≤ d) ∧
      d < dist (Moment.point c k (i+m*(j-i))) (Moment.point c k i) ∧
      dist (Moment.point c k (i+m*(j-i))) (Moment.point c k i) ≤
        (128*T^2*A/η)*d+ε := by
  let gap := fun m : ℕ ↦ dist (Moment.point c k (i+m*(j-i))) (Moment.point c k i)
  obtain ⟨n,u⟩ := escape Ω a s
  have H : ∃ n, d < gap n := ⟨n,v.trans_lt u⟩
  have F := Nat.find_spec H
  have B (w : ℕ) (l : w < Nat.find H) : gap w ≤ d := le_of_not_gt (Nat.find_min H l)
  refine ⟨Nat.find H,B,F,?_⟩
  have h : Nat.find H ≠ 0 := by
    intro k
    rw [k] at F
    simp only [gap,zero_mul,add_zero,dist_self,not_lt_of_ge p.le] at F
  obtain ⟨w,r⟩ := Nat.exists_eq_succ_of_ne_zero h
  have M := B w (by omega)
  have o := one_pos.trans_le Ω.norm
  have b := one_pos.trans_le a
  let ν := d*(16*T*A)/η
  have q : 0 < ν := by unfold ν;positivity
  have f : 16*ν ≤ 1 := by
    unfold ν
    rw [← mul_div_assoc,div_le_iff₀ e]
    rw [le_div_iff₀ (by positivity : 0 < 256*T*A)] at v
    linarith only [v]
  have C : gap w ≤ ν*η/(16*T*A) :=
    M.trans_eq (by unfold ν;field_simp)
  have K := relative_shift a Ω.norm q f Ω s.first.le s.last s.strong s.bounded C
  rw [show j-i+(i+w*(j-i)) = i+Nat.find H*(j-i) by rw [r,Nat.succ_mul];omega] at K
  apply (dist_triangle _ (Moment.point c k j) _).trans
  refine add_le_add (K.trans ((mul_le_mul_of_nonneg_left s.next (by positivity)).trans_eq ?_)) s.gap
  unfold ν
  ring

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
