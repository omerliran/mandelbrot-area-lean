module

public import MandelbrotArea.RimReturnPlaneFlightPass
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
# Orbit points before the first small phase preimage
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
open Rescaling.Span WideFlat
variable {Ψ : ℝ → ℝ}

public lemma protects (h : Shielded c k B) (b : B ≤ A) :
    WideFlat.Shield c k ‖critical k c‖ A := by
  rintro x ⟨i,g,t⟩
  exact (h i g _ t).trans (mul_le_mul_of_nonneg_right b dist_nonneg)

public lemma last (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (h : Shielded c k B) :
    ∃ m ≥ k, WideFlat.Shield c m ‖critical k c‖ B ∧
      ‖critical m c‖ ≤ T*‖critical k c‖ ∧
      ∀ i : ℕ, WideFlat.Shield c i ‖critical k c‖ B → ‖critical i c‖ ≤ T*‖critical k c‖ →
        i ≤ m := by
  have p := norm_pos_iff.mpr (s.no_center k)
  have v := one_pos.trans_le (one_le_mul_of_one_le_of_one_le b scale_one)
  obtain ⟨_,_,_,_,_,_,_,H⟩ := FlightWindow.frequent one_pos le_rfl
  obtain ⟨_,_,F⟩ := H _ one_pos le_rfl
  obtain ⟨n,r,_⟩ := (F s (div_pos p v)).exists
  have d {i} (y : WideFlat.Shield c i ‖critical k c‖ B) : i < n := by
    by_contra! e
    exact ((lt_div_iff₀' v).mp r).not_ge (y.lower s.exceptional_mem.2 b e)
  let I := (Finset.range n).filter fun i ↦
    WideFlat.Shield c i ‖critical k c‖ B ∧ ‖critical i c‖ ≤ T*‖critical k c‖
  have g {i} (a : WideFlat.Shield c i ‖critical k c‖ B) (u : ‖critical i c‖ ≤ T*‖critical k c‖) :
      i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (d a),a,u⟩
  have e := g (protects h le_rfl) (le_mul_of_one_le_left p.le t)
  have u : I.Nonempty := ⟨k,e⟩
  have y := (Finset.mem_filter.mp (I.max'_mem u)).2
  exact ⟨I.max' u,Finset.le_max' _ _ e,y.1,y.2,fun _ a w ↦ Finset.le_max' _ _ (g a w)⟩

public theorem extended_base (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
    ∃ m ≥ k, Extension.Base c m (α*‖critical k c‖) ∧
      ∀ i : ℕ, WideFlat.Shield c i ‖critical k c‖ B → ‖critical i c‖ ≤ T*‖critical k c‖ →
        i ≤ m := by
  obtain ⟨a,v,l,G⟩ := Extension.base (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ t (n:=2)) b)
  have y := one_le_mul_of_one_le_of_one_le b scale_one
  have j := one_pos.trans_le y
  let α := a/(B*scaleCost)
  have A : 0 < α := div_pos v j
  refine ⟨α,A,div_le_one_of_le₀ (l.trans y) j.le,?_⟩
  intro c k s W
  obtain ⟨m,f,h,q,w⟩ := last s b t W
  have H : Shielded c m (T^2*B) := by
    intro i o x e
    have g := pow_le_pow_left₀ (norm_nonneg _) q 2
    rw [mul_pow] at g
    rw [mul_assoc]
    exact g.trans (mul_le_mul_of_nonneg_left (h x ⟨i,o,e⟩) (sq_nonneg _))
  have Y := G s.exceptional_mem.2 H
  have p := mul_pos A (norm_pos_iff.mpr (s.no_center k))
  have U : α*‖critical k c‖ ≤ a*‖critical m c‖ := by
    unfold α
    rw [div_mul_eq_mul_div,div_le_iff₀ j]
    linarith only [mul_le_mul_of_nonneg_left (h.lower s.exceptional_mem.2 b le_rfl) v.le]
  refine ⟨m,f,⟨p,fun i r ↦ U.trans (Y.earlier i r),?_⟩,w⟩
  exact Y.clear.shrink (by positivity)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ p.le U 2) (by norm_num))

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
