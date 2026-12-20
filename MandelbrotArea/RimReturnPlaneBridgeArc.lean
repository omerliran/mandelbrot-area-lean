module

public import MandelbrotArea.RimReturnPlaneBridgeBend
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
# Uniformly injective bending on a tube around the segment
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

public lemma bend_inj (w : b ≠ a) (p : 0 < s) (q : s < 1/8) :
    InjOn (bend a b s) (ball 0 2) := by
  intro x X y Y e
  have F := mul_left_cancel₀ (sub_ne_zero.mpr w) (add_left_cancel e)
  have T : (x-y)*(1+Complex.I*s*(1-x-y)) = 0 := by
    linear_combination F
  rcases mul_eq_zero.mp T with u|u
  · exact sub_eq_zero.mp u
  have r : Complex.I*s*(1-x-y) = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm];exact u)
  have l := congrArg (‖·‖) r
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p,norm_neg,norm_one] at l
  have A : ‖(1:ℂ)-x-y‖ ≤ 5 := by
    have U := norm_sub_le (1:ℂ) x
    rw [norm_one] at U
    linarith only [norm_sub_le (1-x) y,U,mem_ball_zero_iff.mp X,mem_ball_zero_iff.mp Y]
  linarith only [mul_le_mul_of_nonneg_left A p.le,l,q]

public lemma bend_analytic (a b : ℂ) (s : ℝ) : Differentiable ℂ (bend a b s) := by
  unfold bend
  fun_prop

@[expose] public def unitInterval : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1

public lemma interval_compact : IsCompact unitInterval :=
  isCompact_Icc.image Complex.continuous_ofReal

public lemma bend_tube (o : IsOpen D) (w : b ≠ a) (p : 0 < s) (q : s < 1/8)
    (m : ∀ t ∈ Icc (0 : ℝ) 1, bend a b s t ∈ D) :
    ∃ δ : ℝ, 0 < δ ∧ InjOn (bend a b s) (cthickening δ unitInterval) ∧
      MapsTo (bend a b s) (cthickening δ unitInterval) D := by
  have O := (isOpen_ball (x := (0:ℂ)) (ε := 2)).inter
    (o.preimage (bend_analytic a b s).continuous)
  have V : unitInterval ⊆ ball 0 2 ∩ bend a b s ⁻¹' D := by
    rintro _ ⟨t,v,rfl⟩
    refine ⟨mem_ball_zero_iff.mpr ?_,m t v⟩
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg v.1]
    exact v.2.trans_lt (by norm_num)
  obtain ⟨δ,d,T⟩ := interval_compact.exists_cthickening_subset_open O V
  exact ⟨δ,d,(bend_inj w p q).mono (T.trans inter_subset_left),fun _ h ↦ (T h).2⟩

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
