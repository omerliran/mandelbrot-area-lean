module

public import MandelbrotArea.RimReturnPlaneBridgeThin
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
# A relatively compact analytic disk joining two prescribed points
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
open Continuation Duo
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

public theorem line_disk (p : 0 < δ) :
    ∃ f : ℂ → ℂ, Univalent.Sheet f ∧ f 0 = 0 ∧ 1 ∈ f '' Renorm.disk ∧
      MapsTo f Renorm.disk (cthickening δ unitInterval) := by
  let M := (1+Real.pi)/δ
  have H : 0 < M := by unfold M; positivity
  let ρ := 1-Real.exp (-(M+1))
  have q : 1-Real.exp (-M) < ρ := by
    unfold ρ
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith)) _
  have v : 0 < ρ := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr H))).trans q
  have r : ρ < 1 := sub_lt_self _ (Real.exp_pos _)
  have e : 1/M+Real.pi/M = δ := by
    rw [← add_div]
    unfold M
    field_simp
  exact ⟨_,needle_sheet H v r,needle_zero _ _,needle_one H q,e ▸ thin H v rfl⟩

/-- In an open plane domain with countable complement any two
points lie in a common relatively compact univalent disk, with
the first point prescribed as the image of the origin. -/
public theorem path_disk (o : IsOpen D) (h : Dᶜ.Countable) (m : a ∈ D) (n : b ∈ D) :
    ∃ (f : ℂ → ℂ) (U : Set ℂ), Univalent.Sheet f ∧ f 0 = a ∧ b ∈ f '' Renorm.disk ∧
      MapsTo f Renorm.disk U ∧ IsCompact U ∧ U ⊆ D := by
  by_cases e : b = a
  · subst b
    obtain ⟨r,p,W⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds m)
    let v : ℂ := ↑(r/2)
    have d : ‖v‖ = r/2 := by
      rw [show v = ↑(r/2) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos p)]
    have q := norm_pos_iff.mp (d.symm ▸ half_pos p : 0 < ‖v‖)
    have j : a+v*0 = a := by simp
    refine ⟨fun z ↦ a+v*z,closedBall a (r/2),⟨?_,?_⟩,j,⟨0,Charts.center_mem,j⟩,?_,
      isCompact_closedBall _ _,(closedBall_subset_ball (half_lt_self p)).trans W⟩
    · intro x _
      exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    · exact fun _ _ _ _ u ↦ mul_left_cancel₀ q (add_left_cancel u)
    intro z g
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,d]
    exact mul_le_of_le_one_right (half_pos p).le (mem_ball_zero_iff.mp g).le
  obtain ⟨s,v,r,P⟩ := bend_good h m n e
  obtain ⟨δ,p,I,M⟩ := bend_tube o e v r P
  obtain ⟨f,H,Z,⟨w,W,K⟩,U⟩ := line_disk p
  refine ⟨bend a b s ∘ f,bend a b s '' cthickening δ unitInterval,
    ⟨fun x z ↦ ((bend_analytic _ _ _).analyticAt _).comp (H.ana _ z),
    I.comp H.inj U⟩,?_,⟨w,W,?_⟩,fun z y ↦ ⟨f z,U y,rfl⟩,
    interval_compact.cthickening.image (bend_analytic _ _ _).continuous,M.image_subset⟩
  · simp [Z,bend]
  · simp [K,bend]

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
