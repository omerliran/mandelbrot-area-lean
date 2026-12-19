module

public import MandelbrotArea.RimReturnPlaneDuoGerm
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
# A uniform bound for all return maps on the same disk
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

public lemma lag_analytic (c : ℂ) (k i j : ℕ) : AnalyticOnNhd ℂ (lagMap c k i j) univ := by
  intro z _
  have a : AnalyticAt ℂ (fun z ↦ critical i c + critical k c*z) z :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact (((iterate_entire c (j-i) _ (mem_univ _)).comp a).sub analyticAt_const).div_const

public lemma lag_zero (l : i ≤ j) :
    ‖lagMap c k i j 0‖ = dist (Moment.point c k j) (Moment.point c k i) := by
  rw [lagMap,mul_zero,add_zero,critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,
    ← critical_eq,← critical_eq,norm_div,← dist_eq_norm,Moment.point,Moment.point,scale_dist]

public theorem lag_bound (Ω : Source c k r R A B δ) (t : 1 ≤ T)
    (g : Revisit c k i j T η ε) (s : ε ≤ 1) (d : ‖z‖ < (1/16)*η/(16*T*A)) :
    ‖lagMap c k i j z‖ ≤ T+1 := by
  have p := Ω.pos
  let x := critical i c+critical k c*z
  have b : dist x (critical i c)/r = ‖z‖ := by
    rw [dist_eq_norm,show x = _ from rfl,add_sub_cancel_left,norm_mul,Ω.final,
      mul_div_cancel_left₀ _ p.ne']
  obtain ⟨y,h,l⟩ := lift_point t Ω.norm (by norm_num : 0 < (1:ℝ)/16) (by norm_num) Ω
    (g.first.le.trans g.last) g.strong g.bounded (b.le.trans d.le)
  have f := disk_entry Ω g.last g.next (by norm_num : 0 < (1:ℝ)/16) (by norm_num) h
  have H : (quad c)^[j-i] x = (quad c)^[j] y := by
    rw [← l,← iterate_add_apply,Nat.sub_add_cancel g.first.le]
  have v : lagMap c k i j z =
      ((quad c)^[j] y-critical j c)/critical k c +
      (Moment.point c k j-Moment.point c k i) := by
    change ((quad c)^[j-i] x-critical i c)/critical k c = _
    rw [H,Moment.point,Moment.point,← sub_div,← add_div,sub_add_sub_cancel]
  rw [v]
  refine (norm_add_le _ _).trans (add_le_add (f.trans ?_) ?_)
  · linarith only [t]
  rw [← dist_eq_norm]
  exact g.gap.trans s

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
