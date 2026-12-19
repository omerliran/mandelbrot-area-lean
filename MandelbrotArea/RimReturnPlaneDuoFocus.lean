module

public import MandelbrotArea.RimReturnPlaneDuoDepth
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
# A limiting location of the repeated strong visits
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

variable {Q : ℕ → ℕ → Prop}

/-- A limiting location of a close pair. Q is an optional extra test on the
prefix and the first visit. -/
@[expose] public def Focused (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (B T η : ℝ)
    (Q : ℕ → ℕ → Prop) (x : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧ ∃ i j,
    Revisit c (κ₀ v) i j T η ε ∧ Q (κ₀ v) i ∧ dist (Moment.point c (κ₀ v) i) x ≤ ε

public lemma Focused.fine (h : Focused l c κ₀ B T η Q x) :
    Fine l c κ₀ B T η := by
  intro ε p
  filter_upwards [h ε p] with i g
  obtain ⟨a,b,d,f,_⟩ := g
  exact ⟨a,b,d,f⟩

public theorem focus (L : Ultrafilter ι)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      ∃ i j, Revisit c (κ₀ v) i j T η ε ∧ Q (κ₀ v) i) :
    ∃ x ∈ closedBall (0:ℂ) T, Focused (L:Filter ι) c κ₀ B T η Q x := by
  by_contra! F
  let U := fun (x : ℂ) (v : ι) (ε : ℝ) ↦ ¬ (Shielded c (κ₀ v) B ∧ ∃ i j,
    Revisit c (κ₀ v) i j T η ε ∧ Q (κ₀ v) i ∧ dist (Moment.point c (κ₀ v) i) x ≤ ε)
  have H (x : ℂ) (w : x ∈ closedBall (0:ℂ) T) :
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ v in (L:Filter ι), ∀ y ∈ ball x r, ∀ ε ≤ r, U y v ε := by
    obtain ⟨d,p,u⟩ := not_forall.mp (F x w) |>.imp fun _ g ↦ not_imp.mp g
    refine ⟨d/2,half_pos p,?_⟩
    filter_upwards [Ultrafilter.eventually_not.mpr u] with v q y g ε e
    rintro ⟨s,i,j,r,m,a⟩
    apply q
    exact ⟨s,i,j,r.relax (e.trans (half_le_self p.le)),m,
      (dist_triangle _ y _).trans (by linarith only [a,e,mem_ball.mp g])⟩
  obtain ⟨d,p,u⟩ := uniform_compact (U:=U) (isCompact_closedBall (0:ℂ) T) H
  obtain ⟨v,V,s,i,j,r,m⟩ := (u.and (h d p)).exists
  exact V _ (mem_closedBall_zero_iff.mpr r.bounded)
    ⟨s,i,j,r,m,by rw [dist_self]; exact p.le⟩

public theorem Focused.missing [l.NeBot] (h : Focused l c κ₀ B T η Q x) :
    x ∉ domain l c κ₀ (fun v ↦ κ₀ v+1) := by
  rintro ⟨r,p,H⟩
  obtain ⟨v,V,_,i,j,s,_,z⟩ := (H.and (h _ (half_pos p))).exists
  exact (half_lt_self p).not_ge ((V.2 i (Nat.lt_succ_of_le
    (s.first.le.trans s.last))).trans z)

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
