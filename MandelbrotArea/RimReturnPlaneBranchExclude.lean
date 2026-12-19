module

public import MandelbrotArea.RimReturnPlaneBranchSupply
public import MandelbrotArea.RimReturnPlaneBranchControl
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
# Six marked values exclude a nonzero limit without regularity at any post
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Branch
open scoped ComplexConjugate
variable {σ₀ : Type} [Fintype σ₀] {D₁ : σ₀ → ℂ → ℂ} {y₁ : Fin 6 → ℂ}
/-- No common nonzero form, analytic off a closed countable set, can
carry pullback laws for six distinct marked values. -/
public theorem six (l : Injective y₁) (w : ∀ i, y₁ i ∈ criticalValues H O) : False := by
  obtain ⟨f,a,b,L,v,d,u,e,_⟩ := w 0
  apply explosion L.sheetMap.hol v d u e
  apply L.form.small.mono
  intro x m g
  obtain ⟨r,p,k⟩ := Metric.isOpen_iff.mp L.form.op x g
  apply m
  refine spreads l L.sheetMap.hol v u p ?_
  intro z t n i q
  exact forced_critical L (k t) n (q.symm ▸ w i)

/-- The limit may now be singular at every marked value, and even on
an arbitrary closed countable set. -/
public theorem exclude (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ {κ₀ Z₀ H O U},
    (∀ i, ‖critical (κ₀ i) c‖ < r) → Tested c κ₀ (L:Filter ι) Z₀ B →
    IsOpen O → (Oᶜ).Countable → AnalyticOnNhd ℂ H O →
    IsOpen U → Dense U → (∀ x ∈ U, Regular (L:Filter ι) (forms c κ₀ Z₀) H x) →
    EqOn H 0 O := by
  obtain ⟨r,K,p,_,V⟩ := values L s h b 6
  refine ⟨r,p,?_⟩
  intro κ₀ Z₀ H O U w T o e a u d R
  by_contra z
  obtain ⟨I,j,Y⟩ := V w T o e a z u d R
  let F : Fin 6 ≃ I := (Fintype.equivFinOfCardEq
    (show Fintype.card I = 6 by rw [Fintype.card_coe,j])).symm
  exact six (Subtype.val_injective.comp F.injective) (fun i ↦ (Y _ (F i).property).1)

public lemma all_posts (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ i, Shielded c (κ₀ i) B) :
    ((domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i + 1))ᶜ).Countable := by
  apply ((post_countable L s b h).insert 0).mono
  intro z m
  by_cases k : z = 0
  · exact Or.inl k
  apply Or.inr
  rintro ⟨r,t,q⟩
  apply m
  refine ⟨_,lt_min t (norm_pos_iff.mpr k),?_⟩
  filter_upwards [q] with i a
  exact ⟨min_le_right _ _,fun j v ↦ (min_le_left _ _).trans (a _ (Nat.le_of_lt_succ v))⟩

public theorem zero (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ {κ₀ Z₀ H},
    (∀ i, ‖critical (κ₀ i) c‖ < r) → Tested c κ₀ (L:Filter ι) Z₀ B →
    AnalyticOnNhd ℂ H (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)) →
    (∀ x ∈ clear (L:Filter ι) c κ₀, 0 < ‖x‖ →
      Regular (L:Filter ι) (forms c κ₀ Z₀) H x) →
    EqOn H 0 (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)) := by
  obtain ⟨r,p,W⟩ := exclude L s h b
  refine ⟨r,p,?_⟩
  intro κ₀ Z₀ H m T a q
  obtain ⟨U,_,_,o,u,Q⟩ := clear_domain s b L T.shield
  apply W m T domain_open (all_posts L s b T.shield) a o u
  intro x e
  exact q x (Q _ (.inr e)).2 (Q _ (.inr e)).1

end Branch

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
