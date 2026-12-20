module

public import MandelbrotArea.RimReturnPlaneOrderedCompare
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
# Packing with only one direction of avoidance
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
/-- Ordered packing near a base value with two common omissions. The
derivative cost can be prescribed independently of the number of disks. -/
public theorem packing (d : 0 < δ) (e : 0 < ε) (b : 1 ≤ B) (v : 0 < C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c p q : ℂ} {D : ℝ} {U : Set ℂ} {J : Finset ℕ}
      {G : ℕ → ℂ → ℂ} {V : ℕ → ℂ},
      0 < D → A*dist p c < D → D ≤ B*dist p q → dist p q ≤ C*D →
      IsOpen U → c ∈ U → (∃ R : ℝ, 0 < R ∧ U ⊆ ball c R) → p ∉ U → q ∉ U →
      Sequence c U J G V → (∀ i ∈ J, δ*D ≤ dist (G i 0) c) →
      ∑ i ∈ J, Univalent.Punctured.loss (V i) ≤ ε := by
  let r : ℝ := 32/(32+ε)
  let t : ℝ := (1+r)/2
  have r₀ : 0 < r := by unfold r;positivity
  have r₁ : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have t₀ : 0 < t := by unfold t;positivity
  have t₁ : t < 1 := by unfold t;linarith
  have t₂ : r < t := by unfold t;linarith
  obtain ⟨A,k,K⟩ := squeeze d r₀ t₂ b v
  refine ⟨A,k,?_⟩
  rintro c p q D U J G V u a l w o y ⟨R,R₀,Y⟩ P Q s m
  obtain ⟨ρ,h,i⟩ := Metric.isOpen_iff.mp o c y
  obtain ⟨F,f,H⟩ := finite_avoidance t₀ t₁ h i R₀ Y
  have r' : ball (0:ℂ) t ⊆ Renorm.disk := ball_subset_ball t₁.le
  have F₀ : AnalyticOnNhd ℂ F (ball 0 t) := fun _ x ↦ f.ana _ (r' x)
  have L := K u a l w F₀ f.at_zero (fun z x g ↦ P (g ▸ H x)) (fun z x g ↦ Q (g ▸ H x))
  have S : MapsTo F (closedBall 0 r) (remaining U J G) := by
    intro z t'
    refine ⟨H (closedBall_subset_ball t₂ t'),?_⟩
    intro j x q₀
    have b := mem_ball.mp (L t')
    rw [q₀] at b
    exact b.not_ge (m j x)
  have M := s.sum f r₀ r₁ i h S
  unfold r at M
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at M
  linarith only [M]

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
