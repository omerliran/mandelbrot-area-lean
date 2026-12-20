module

public import MandelbrotArea.RimReturnPlaneSeparatorEnds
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
# Separation and boundedness at the first visit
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

/-- No inverse image through the remaining time meets a small
disk about the first visit. -/
public lemma Ends.separation (w : Ends c k i m B T η) (Ω : Source c k r R A B δ)
    (t : 1 ≤ T) (l : j ≤ m+1) (e : (quad c)^[j] z = 0) :
    (1/16)*η/(16*T*A) < dist z (critical i c)/r := by
  by_contra! h
  obtain ⟨y,a,g⟩ := lift_point t Ω.norm (by norm_num : 0 < (1:ℝ)/16)
    (by norm_num) Ω w.lt.le w.first w.size h
  have p := Ω.clear.pos
  have b : y ∈ ball c R := ball_subset_ball (by linarith only [p] : (1/16)*R ≤ R) a
  apply Ω.clear.avoids (j+i) ((Nat.add_le_add_right l _).trans_eq w.time) y b
  rw [iterate_add_apply,g,e]

public lemma start_scale (s : InfiniteReturns c) (κ : ι → ℕ) (v : ι) (i : ℕ) (z : ℂ) :
    critical (κ v) c*(Moment.point c (κ v) i + z) =
      critical i c+critical (κ v) c*z := by
  rw [Moment.point,mul_add,mul_div_cancel₀ _ (s.no_center _)]

@[expose] public def mark (c : ℂ) (κ I : ι → ℕ) (v : ι) :=
  Moment.point c (κ v) (I v)

/-- A uniform disk of local boundedness at zero. -/
public lemma start_disk {v : ι} (w : Ends c (κ₀ v) (I₀ v) (ν₀ v) B T η)
    (Ω : Source c (κ₀ v) r R A B δ) (t : 1 ≤ T)
    (h : ‖z‖ < (1/16)*η/(16*T*A)) :
    ‖segment c κ₀ ν₀ (mark c κ₀ I₀) v z‖ ≤ 2 := by
  let u := critical (κ₀ v) c
  let x := critical (I₀ v) c+u*z
  have p := Ω.pos
  have b : dist x (critical (I₀ v) c)/r = ‖z‖ := by
    rw [dist_eq_norm,show x = _ from rfl,add_sub_cancel_left,norm_mul,Ω.final,
      mul_div_cancel_left₀ _ p.ne']
  obtain ⟨y,a,g⟩ := lift_point t Ω.norm (by norm_num : 0 < (1:ℝ)/16)
    (by norm_num) Ω w.lt.le w.first w.size (b.le.trans h.le)
  have j : ‖Moment.point c (κ₀ v) (κ₀ v)‖ ≤ 1 := by
    rw [Moment.point,div_self (Ω.returns.no_center _),norm_one]
  have f := disk_entry Ω le_rfl j (by norm_num : 0 < (1:ℝ)/16) (by norm_num) a
  have H : (quad c)^[ν₀ v+1] x = (quad c)^[κ₀ v] y := by
    rw [← g,← iterate_add_apply,w.time]
  have F : segment c κ₀ ν₀ (mark c κ₀ I₀) v z =
      ((quad c)^[κ₀ v] y-u)/u + 1 := by
    rw [segment,returns,mark,start_scale Ω.returns,H,sub_div,div_self (Ω.returns.no_center _),
      sub_add_cancel]
  rw [F]
  apply (norm_add_le _ _).trans
  rw [norm_one]
  linarith only [f]

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
