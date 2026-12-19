module

public import MandelbrotArea.RimReturnPlaneDuoTimed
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
# Interior collisions force new positions on all small scales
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

variable {u₀ : ℕ}

/-- An interior collision creates an accumulation point of genuinely new
positions. These posts are all at unbounded precritical depth, and the
limiting prefix is locally isolated there. -/
public theorem interior_deep (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u₀ ε (κ₀ i)) :
    let D := domain (L:Filter ι) c κ₀ (fun v ↦ κ₀ v+1)
    let Z := postLimit (L:Filter ι) c κ₀
    let U := deepLimit (L:Filter ι) c κ₀
    U = Z ∩ D ∧ ∃ x : ℂ, ∃ r C : ℝ, x ≠ 0 ∧ x ∉ D ∧ 0 < r ∧ 1 < C ∧
      (∀ z : ℂ, 0 < dist z x → dist z x ≤ C*r → z ∈ D) ∧
      ∀ d : ℝ, 0 < d → d ≤ r → ∃ z ∈ U, d ≤ dist z x ∧ dist z x ≤ C*d := by
  intro D Z U
  obtain ⟨θ,R₀,N,x,v,y,H⟩ := interior_focus L s b t e w
  have u := H.nonzero s b
  have a : 1 ≤ T+1 := by linarith only [t]
  have V := H.fine.deep s b a v
  obtain ⟨ρ,q,Q⟩ := isolated L u (half_pos y) (local_bound y H)
  obtain ⟨r,C,p,g,J⟩ := H.annuli L s b a v
  have G := zero_lt_one.trans g
  have F : C*min r (ρ/C) ≤ ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ G).mp (min_le_right _ _)
  refine ⟨V,x,min r (ρ/C),C,u,H.missing,lt_min p (div_pos q G),g,
    fun z i j ↦ Q z i (j.trans F),?_⟩
  intro d I K
  obtain ⟨z,m,n,h⟩ := J _ I (K.trans (min_le_left _ _))
  have A := Q z (I.trans_le n) (h.trans ((mul_le_mul_of_nonneg_left K G.le).trans F))
  refine ⟨z,?_,n,h⟩
  unfold U
  rw [V]
  exact ⟨m,A⟩

public theorem interior_not_closed (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u₀ ε (κ₀ i)) :
    ¬IsClosed (deepLimit (L:Filter ι) c κ₀) := by
  obtain ⟨_,x,r,C,_,m,p,g,_,W⟩ := interior_deep L s b t e w
  intro H
  have a := zero_lt_one.trans g
  apply m
  apply deep_inside
  rw [← H.closure_eq,Metric.mem_closure_iff]
  intro ε h
  obtain ⟨z,j,_,d⟩ := W _ (lt_min p (div_pos (half_pos h) a)) (min_le_left _ _)
  refine ⟨z,j,?_⟩
  rw [dist_comm]
  exact d.trans_lt ((mul_le_mul_of_nonneg_left (min_le_right _ _) a.le).trans_lt
    (by rw [mul_div_cancel₀ _ a.ne'];exact half_lt_self h))

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
