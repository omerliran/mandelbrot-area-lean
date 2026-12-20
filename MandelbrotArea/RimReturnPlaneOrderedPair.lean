module

public import MandelbrotArea.RimReturnPlaneOrderedPacking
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
# Early and late preimages of the critical point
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

public lemma early_hole (s : InfiniteReturns c) (k : ℕ) :
    ∃ q : ℂ, ∃ i ≤ k, (quad c)^[i] q = 0 ∧ dist q c ≤ 2*10^121*‖critical k c‖^2 := by
  have W : Carve.Clearance.Outside c (k+1) (1/2) := by
    intro X _ w t z
    apply s.exceptional_mem.2
    change c ∈ attracting
    rw [← components_cover,← z]
    apply mem_iUnion.mpr
    refine ⟨X,?_⟩
    rw [← Dirichlet.image]
    exact ⟨w,mem_ball_zero_iff.mpr (by linarith only [t]),rfl⟩
  obtain ⟨q,⟨i,a,d⟩,e⟩ := Carve.Clearance.earlier W (by norm_num) le_rfl (Nat.lt_succ_self k)
  exact ⟨q,i,by omega,d,by linarith only [e]⟩

public lemma pair_distance (s : InfiniteReturns c)
    (b : 1 ≤ B) (h : Shielded c k B) (g : 2*B ≤ A)
    (d : A*dist p₀ c < ‖critical k c‖^2) :
    ∃ q : ℂ, ∃ i ≤ k, (quad c)^[i] q = 0 ∧
      ‖critical k c‖^2 ≤ 2*B*dist p₀ q ∧ dist p₀ q ≤ 10^122*‖critical k c‖^2 := by
  obtain ⟨q,i,a,t,e⟩ := early_hole s k
  have m := (mul_le_mul_of_nonneg_right g (dist_nonneg (x:=p₀) (y:=c))).trans_lt d
  have u : dist p₀ c < ‖critical k c‖^2 :=
    (le_mul_of_one_le_left dist_nonneg (by linarith only [b] : 1 ≤ 2*B)).trans_lt m
  have v := h i a q t
  refine ⟨q,i,a,t,?_,?_⟩
  · have Y := mul_le_mul_of_nonneg_left (dist_triangle_left q c p₀) (by linarith : 0 ≤ B)
    linarith only [m,Y,v]
  linarith only [dist_triangle_right p₀ q c,u,e,sq_nonneg ‖critical k c‖]

public lemma outside_orbit (c : ℂ) (g : 2+‖c‖ ≤ ‖x‖) (i : ℕ) :
    ‖x‖ ≤ ‖(quad c)^[i] x‖ := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [iterate_succ_apply',quad]
    have m := norm_sub_le (((quad c)^[i] x)^2+c) c
    rw [add_sub_cancel_right,norm_pow] at m
    nlinarith only [m,g,ih,norm_nonneg c]

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
