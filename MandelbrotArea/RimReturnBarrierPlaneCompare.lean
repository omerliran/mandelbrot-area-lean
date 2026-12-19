module

public import MandelbrotArea.RimReturnBarrierPlaneProduct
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
# An analytic comparison on the superlevel set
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
namespace Barrier
open Pushforward.Rings
variable {Z : ℕ → ℂ}

open Pushforward

public lemma product_analytic (Z : ℕ → ℂ) (k : ℕ) (z : ℂ) :
    AnalyticAt ℂ (product Z k) z := by
  have t := (Rings.indices k).analyticAt_prod (𝕜:=ℂ) (c:=z)
    (f:=fun i w ↦ w - Z i) (fun i _ ↦ analyticAt_id.sub analyticAt_const)
  rw [show product Z k = ∏ n ∈ Rings.indices k, (fun w : ℂ ↦ w - Z n) from by
    ext1 w
    simp only [product,Finset.prod_apply]]
  exact t

namespace Nodes
variable (Ω : Nodes Z k x R)
include Ω

public lemma far (j : 5*R ≤ dist z x) : (4*R)^k ≤ ‖product Z k z‖ := by
  have p := Ω.pos
  have m (i) (l : i ∈ Rings.indices k) : 4*R ≤ ‖z-Z i‖ := by
    rw [← dist_eq_norm]
    linarith only [j,Ω.bound l,dist_triangle z (Z i) x]
  simpa only [Finset.prod_const,card,product,norm_prod] using
    (Finset.prod_le_prod₀ (fun i _ ↦ by positivity) m)

public lemma near (j : dist z x ≤ R) : ‖product Z k z‖ ≤ (2*R)^k := by
  have m (i) (l : i ∈ Rings.indices k) : ‖z-Z i‖ ≤ 2*R := by
    rw [← dist_eq_norm]
    linarith only [j,Ω.bound l,dist_triangle_right z (Z i) x]
  simpa only [Finset.prod_const,card,product,norm_prod] using
    (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) m)

public lemma barrier (j : dist z x ≤ R) (p : 0 ≤ B)
    (d : ‖product Z k z‖ ≠ 0)
    (q : ‖f z ^ k / product Z k z ^ m‖ ≤ (B/(4*R)^m)^k) :
    ‖f z‖ ≤ B*(1/2)^m := by
  have r := Ω.pos
  rw [norm_div,norm_pow,norm_pow,div_le_iff₀ (pow_pos (lt_of_le_of_ne
    (norm_nonneg _) (Ne.symm d)) _)] at q
  apply le_of_pow_le_pow_left₀ Ω.size.ne' (by positivity)
  have a := Ω.near j
  calc
    _ ≤ (B/(4*R)^m)^k*‖product Z k z‖^m := q
    _ ≤ (B/(4*R)^m)^k*((2*R)^k)^m := by gcongr
    _ = _ := by
      rw [← pow_mul, mul_comm k, pow_mul,← mul_pow,div_mul_eq_mul_div,
        mul_div_assoc,← div_pow]
      congr 3
      field_simp
      ring
end Nodes

public lemma estimate (p : 0 < R) (b : 0 ≤ B) (w : 0 < C)
    (a : ‖f z‖ ≤ B * (C/(4*R))^m) (d : C^k ≤ ‖product Z k z‖) :
    ‖f z ^ k / product Z k z ^ m‖ ≤ (B/(4*R)^m)^k := by
  rw [norm_div,norm_pow,norm_pow,div_le_iff₀ (pow_pos ((pow_pos w k).trans_le d) m)]
  calc
    _ ≤ (B*(C/(4*R))^m)^k := by gcongr
    _ = (B/(4*R)^m)^k*(C^k)^m := by
      rw [← pow_mul,mul_comm k,pow_mul,← mul_pow,div_pow,div_mul_eq_mul_div,mul_div_assoc]
    _ ≤ _ := by gcongr

end Barrier

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
