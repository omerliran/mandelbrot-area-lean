module

public import MandelbrotArea.RimReturnPlaneVanish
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
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Convergence on an arbitrary dense open set suffices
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
/-- Dense open convergence is enough, with no convergence hypothesis
on any prescribed punctured disk or at any individual post. -/
public theorem dense_zero [l.NeBot] (s : InfiniteReturns c)
    (b : 1 ≤ B) (k : 1 ≤ K) (T : Tested c κ₀ l Z₀ B)
    (a : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K)
    (h : AnalyticOnNhd ℂ H univ)
    (o : IsOpen U) (u : Dense U)
    (w : ∀ x ∈ U, Regular l (forms c κ₀ Z₀) H x) : H = 0 := by
  obtain ⟨ρ,r,J⟩ := saturate s b k T
  have v₀ := norm_pos_iff.mp (one_pos.trans_le a.scale)
  obtain ⟨V,g,⟨y,m⟩,q,z⟩ := section_open (ball 0 1) isOpen_ball
    (mem_ball_zero_iff.mpr a.inside) Subset.rfl a.family a.inside a.zero v₀ o u r
  let S := U ∩ (fun z : ℂ ↦ -z) ⁻¹' U
  have D : Dense S := u.inter_of_isOpen_left (u.preimage (Homeomorph.neg ℂ).isOpenMap) o
  have O : IsOpen S := o.inter (o.preimage continuous_neg)
  have M : IsOpen (region G V) :=
    (open_image g (a.family.analytic.mono q) (a.family.injective.mono q)).preimage
      (continuous_id'.pow 2)
  obtain ⟨t,d⟩ := IsAlgClosed.exists_pow_nat_eq (G y) (by decide : 0 < (2:ℕ))
  obtain ⟨x,⟨l,i,e⟩,R⟩ := D.inter_open_nonempty _ M ⟨t,y,m,d.symm⟩
  let W := (fun x : ℂ ↦ x^2) '' S
  have E : G l ∈ W := ⟨x,R,e.symm⟩
  have B₁ : V ∩ G ⁻¹' W ∈ 𝓝 l := inter_mem (g.mem_nhds i)
    ((a.family.analytic _ (q i)).continuousAt ((square_open S O).mem_nhds E))
  obtain ⟨δ,v₁,q₁⟩ := Metric.mem_nhds_iff.mp B₁
  refine direct_zero s b T.shield a h isOpen_ball ⟨l,mem_ball_self v₁⟩
    (q₁.trans (inter_subset_left.trans q)) ?_
  intro y j t k
  obtain ⟨f,p₀⟩ := z y (q₁ j).1
  have U₀ : t ∈ U := by
    obtain ⟨b,d,g⟩ := (show G y ∈ W from (q₁ j).2)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (k.trans g.symm) with Q|Q
    · exact Q.symm ▸ d.1
    · rw [Q]
      exact d.2
  exact J a (p₀ t k).1 (p₀ t k).2 (mem_ball_zero_iff.mp (q (q₁ j).1)) k (w _ U₀) (w _ f)

public theorem exclude (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ {κ₀ Z₀ U H},
    (∀ i, ‖critical (κ₀ i) c‖ < r) → Tested c κ₀ (L:Filter ι) Z₀ B →
    AnalyticOnNhd ℂ H univ → IsOpen U → Dense U →
    (∀ x ∈ U, Regular (L:Filter ι) (forms c κ₀ Z₀) H x) → H = 0 := by
  obtain ⟨K,r,d,p,Q⟩ := joint L s h b 1
  refine ⟨r,p,?_⟩
  intro κ₀ Z₀ U H r₀ T a o u W
  obtain ⟨_,_,Z⟩ := Q r₀ T.shield
  obtain ⟨_,_,_,_,_,_,g⟩ := Z 0
  exact dense_zero s b d T g a o u W

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
