module

public import MandelbrotArea.RimReturnPlaneOrderedTrials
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
# Recovering an actual critical value from a failed inverse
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
/-- Follow an inverse until the first step that would require taking a
square root across zero. The given suffix lives inside this last chart. -/
public lemma stop_root (p : 0 < R)
    (l : Lift c g y m R) (v : g y = (quad c)^[i] z)
    (b : blocked c z y (m+i) R) :
    ∃ j, m ≤ j ∧ j < m+i ∧ ∃ G, Lift c G y j R ∧
      G y = (quad c)^[m+i-j] z ∧ ∃ w ∈ ball y R, G w = c := by
  induction i generalizing m g with
  | zero =>
    simp only [iterate_zero_apply] at v
    exact (b ⟨_,l,v⟩).elim
  | succ i ih =>
    by_cases h : ∃ w ∈ ball y R, g w = c
    · exact ⟨m,le_rfl,by omega,g,l,by rwa [show m+(i+1)-m=i+1 by omega],h⟩
    have f : AnalyticOnNhd ℂ (fun w ↦ g w-c) (ball y R) :=
      fun w a ↦ (l.ana w a).sub analyticAt_const
    have u : ∀ w ∈ ball y R, g w-c ≠ 0 := fun w a k ↦ h ⟨_,a,sub_eq_zero.mp k⟩
    obtain ⟨G,a,d,e⟩ := (Shape.disk_patch y R).choose f u (mem_ball_self p)
      (show g y-c = ((quad c)^[i] z)^2 by rw [v,iterate_succ_apply',quad,add_sub_cancel_right])
    have t : Lift c G y (m+1) R := by
      refine ⟨Nat.succ_pos _,p,a,?_⟩
      intro x q
      rw [iterate_succ_apply,quad,← e _ q,sub_add_cancel,l.inv _ q]
    rw [show m+(i+1)=m+1+i by omega] at b ⊢
    obtain ⟨j,X,H⟩ := ih t d b
    exact ⟨j,by omega,H⟩

/-- Every suffix covered by the last chart follows the same critical
orbit when evaluated at the obstructing critical value. -/
public lemma stop_agree (p : 0 < R) (l : Lift c G y j R)
    (v : G y = (quad c)^[n-j] z) (q : j ≤ n)
    (a : w ∈ ball y R) (t : G w = c) (h : Lift c g y m (250*R))
    (d : m ≤ j) (b : g y = (quad c)^[n-m] z) :
    g w = critical (j-m) c := by
  have u := h.pos
  have H := l.suffix (show j-m < j by omega)
  rw [show j-(j-m)=m by omega] at H
  have x : g y = ((quad c)^[j-m] ∘ G) y := by
    rw [comp_apply,v,← iterate_add_apply,b,show j-m+(n-j)=n-m by omega]
  have W := Continuation.agree p (by linarith : R ≤ 250*R) le_rfl h H x a
  rwa [comp_apply,t,← critical_eq] at W

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
