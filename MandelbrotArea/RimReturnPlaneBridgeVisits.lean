module

public import MandelbrotArea.RimReturnPlaneBridgeCharge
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
# Uniform visit counts for normalized test points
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

@[expose] public def region (u : ℂ) (W : Set ℂ) := {z | z/u ∈ W}

/-- The same finite bound on test point visits works for every
observation horizon. Only positive visits prior to zero are counted. -/
public theorem visit_bound (b : 1 ≤ B) (q : 1 ≤ K) (r : 1 ≤ R) (t : 0 < δ) :
    ∃ N : ℕ, ∀ {c x : ℂ} {k : ℕ} {W : Set ℂ} {d : ℝ},
      InfiniteReturns c → Shielded c k B → Root c k K d x → W ⊆ ball 0 R →
      (∀ z ∈ W, separated c k (k+1) z δ) →
      ∀ m, (visits c (critical k c*x) (region (critical k c) W) m).card ≤ N := by
  have A : 1 ≤ (2*K)^2*R := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [q])) r
  have P := one_pos.trans_le q
  obtain ⟨N,H⟩ := Sweep.count b A (show 0 < δ/(2*K^5) by positivity)
  refine ⟨N,?_⟩
  intro c x k W d s h g a D m
  obtain ⟨n,G,p,v,w,y,_⟩ := g
  have z := s.no_center k
  have Y : (quad c)^[n+1] (critical k c*x) = 0 := by
    rw [w.maps_root (by simp) y,mul_zero]
  let I := visits c (critical k c*x) (region (critical k c) W) m
  have U : Set.InjOn (fun j : ℕ ↦ j-1) (I:Set ℕ) := by
    intro i l j L e
    have F := (Finset.mem_filter.mp l).2.1
    have J := (Finset.mem_filter.mp L).2.1
    dsimp at e
    omega
  change I.card ≤ N
  rw [← Finset.card_image_of_injOn U]
  apply H s h
  intro j J
  obtain ⟨i,f,rfl⟩ := Finset.mem_image.mp J
  obtain ⟨i₀,X,Z⟩ := (Finset.mem_filter.mp f).2
  have i₁ : i ≤ n+1 := le_of_not_gt fun l ↦ Z _ l Y
  have l : i-1 ≤ n := by omega
  have E : (quad c)^[i] (critical k c*x) = sectionAt c k (i-1) G 0 := by
    conv_lhs => rw [← Nat.sub_add_cancel i₀,iterate_succ_apply,quad,mul_pow,y,add_comm]
    rfl
  rw [E] at X
  have M := D _ X
  have Q : 0 ∉ W := fun e ↦ by simpa using (t.trans_le (D 0 e).1)
  have L : i-1 < n := by
    by_contra! e
    apply Q
    change sectionAt c k (i-1) G 0 / critical k c ∈ W at X
    rw [← E,show i = n+1 by omega,Y,zero_div] at X
    exact X
  refine ⟨l.trans w.time,charge s w L ?_ ?_⟩
  · have T := mem_ball_zero_iff.mp (a X)
    rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr z)] at T
    exact T.le
  · have F := M.2 (i-1) (Nat.lt_succ_of_le (l.trans w.time))
    rw [dist_comm,dist_eq_norm,← sub_div,norm_div,le_div_iff₀ (norm_pos_iff.mpr z)] at F
    rwa [dist_eq_norm]

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
