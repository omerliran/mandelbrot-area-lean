module

public import MandelbrotArea.RimReturnBarrierPlaneFactor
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
# Control of the nodal product away from a thin neighborhood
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

/-- The nodes need only lie at the selected distances from the center.
Their arguments are free. -/
public structure Nodes (Z : ℕ → ℂ) (k : ℕ) (x : ℂ) (R : ℝ) : Prop where
  size : 0 < k
  pos : 0 < R
  radial : ∀ j ∈ Rings.indices k, dist (Z j) x = R/(k:ℝ)^2*(j:ℝ)^2

@[expose] public def product (Z : ℕ → ℂ) (k : ℕ) (z : ℂ) :=
  ∏ i ∈ Rings.indices k, (z-Z i)

namespace Nodes
variable (Ω : Nodes Z k x R)
include Ω

public lemma bound (l : i ∈ Rings.indices k) : dist (Z i) x ≤ R := by
  have u := Ω.pos
  have v : 0 < (k:ℝ) := by exact_mod_cast Ω.size
  rw [Ω.radial i l]
  apply le_trans _ (div_mul_cancel₀ R (sq_pos_of_pos v).ne').le
  gcongr
  exact (Rings.mem.mp l).2

public lemma apart (u : i ∈ Rings.indices k) (v : j ∈ Rings.indices k)
    (d : dist z (Z i) ≤ dist z (Z j)) :
    R/(2*(k:ℝ)^2) * (|(i:ℝ)-j| * (i+j:ℝ)) ≤ dist z (Z j) := by
  have h : 0 < (k:ℝ) := by exact_mod_cast Ω.size
  have a := dist_triangle_left (Z i) (Z j) z
  have e := abs_dist_sub_le (Z i) (Z j) x
  rw [Ω.radial i u,Ω.radial j v,← mul_sub, sq_sub_sq, abs_mul,
    abs_of_pos (by have := Ω.pos; positivity : 0 < R/(k:ℝ)^2),
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+j)] at e
  rw [show R/(2*(k:ℝ)^2) = R/(k:ℝ)^2/2 by field_simp]
  linarith only [d,a,e]

public lemma lower (d : ∀ j ∈ Rings.indices k, R/(k:ℝ)^2 ≤ dist z (Z j)) :
    (ratio*R)^k ≤ ‖product Z k z‖ := by
  have p := Ω.pos
  have h : 0 < (k:ℝ) := by exact_mod_cast Ω.size
  obtain ⟨i,l,u⟩ := Finset.exists_min_image (Rings.indices k) (fun j ↦ dist z (Z j))
    (show (Rings.indices k).Nonempty from ⟨1,Rings.mem.mpr ⟨le_rfl,Ω.size⟩⟩)
  let A := R/(2*(k:ℝ)^2)
  have F := Finset.prod_le_prod₀ (s:=(Rings.indices k).erase i)
    (fun j _ ↦ by unfold A; positivity :
      ∀ j ∈ (Rings.indices k).erase i, 0 ≤ A*(|(i:ℝ)-j| * (i+j:ℝ)))
    (fun j a ↦ Ω.apart l (Finset.mem_of_mem_erase a) (u j (Finset.mem_of_mem_erase a)))
  have m : A*(2*(i:ℝ)^2) ≤ 2*(k:ℝ)^2*dist z (Z i) := by
    have a : A ≤ dist z (Z i) := (div_le_div_of_nonneg_left p.le (by positivity)
      (by linarith only [sq_nonneg (k:ℝ)] : (k:ℝ)^2 ≤ 2*(k:ℝ)^2)).trans (d i l)
    rw [mul_comm A]
    gcongr
    exact (Rings.mem.mp l).2
  have w := mul_le_mul F m (by unfold A; positivity) (by positivity)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem l,card] at w
  rw [product,norm_prod]
  simp only [← dist_eq_norm]
  apply arithmetic Ω.size p
  apply le_trans (mul_le_mul_of_nonneg_left (Rings.convex (Rings.mem.mp l).2)
    (by positivity))
  rw [← Rings.denom l,← Finset.prod_erase_mul _ _ l]
  change A^k*_ ≤ _
  have a : A^(k-1)*A = A^k := by rw [← pow_succ,Nat.sub_add_cancel Ω.size]
  linear_combination w +
    -(∏ j ∈ (Rings.indices k).erase i, |(i:ℝ)-j| * (i+j:ℝ))*(2*(i:ℝ)^2)*a

end Nodes

end Barrier

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
