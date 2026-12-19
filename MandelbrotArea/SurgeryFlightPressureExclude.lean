module

public import MandelbrotArea.SurgeryFlightPressureDomain
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Exclusion of nonzero polynomial limits on open dense sets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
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

public theorem exclude (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {κ₀ Z₀ U t} {b₀ : Fin (N+1) → ℂ},
    (∀ i, ‖critical (κ₀ i) c‖ < r) → Tested c κ₀ (L:Filter ι) Z₀ B →
    0 < t → IsOpen U → Dense U →
    (∀ x : ℂ, (0 < ‖x‖ ∧ ‖x‖ < t) ∨ x ∈ U →
      Regular (L:Filter ι) (forms c κ₀ Z₀) (poly b₀) x) → b₀ = 0 := by
  obtain ⟨K,r,d,p,Q⟩ := joint L s h b (N+1)
  refine ⟨r,p,?_⟩
  intro κ₀ Z₀ U t b₀ r₀ T t₀ o u W
  obtain ⟨G,y,Z⟩ := Q r₀ T.shield
  obtain ⟨ρ,r₁,J⟩ := saturate s b d T
  by_contra e
  have H (j : Fin (N+1)) : ∃ D V, Trace (G j) (poly b₀) D V := by
    obtain ⟨ν₀,P₀,V₁,Y,p,v,g⟩ := Z j
    have v₀ := norm_pos_iff.mp (one_pos.trans_le g.scale)
    obtain ⟨V,a,f,q,k⟩ := patch g.family g.inside g.zero v₀ o u (lt_min t₀ r₁)
    refine ⟨ball 0 1,V,isOpen_ball,(convex_ball _ _).isPreconnected,mem_ball_self one_pos,
      ⟨p,mem_ball_zero_iff.mpr g.inside,g.zero⟩,g.family.analytic,g.family.injective,
      a,f,q,v,?_⟩
    intro y m z w
    obtain ⟨l,i⟩ := k y m
    obtain ⟨j,x⟩ := i z w
    exact J g j (lt_min_iff.mp x).2 (mem_ball_zero_iff.mp (q m)) w
      (W _ (.inl ⟨j,(lt_min_iff.mp x).1⟩)) (W _ (.inr l))
  have D := count e H y
  rw [Fintype.card_fin] at D
  omega

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
