module

public import MandelbrotArea.RimReturnPlaneExchangeCompare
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
# A countable partition with a common landing disk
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
@[expose] public def routes (c : ℂ) (F : ℂ → ℂ) (U V : Set ℂ) : Set (Set ℂ) :=
  {D | ∃ k g, Trip c U V k g ∧ Flat F g V ∧ D = g '' V ∧ V.Nonempty}

@[expose] public def pool (c : ℂ) (F : ℂ → ℂ) (U V E : Set ℂ) : Set ℂ :=
  {z | ∃ k g, Trip c U V k g ∧ Flat F g V ∧ z ∈ g '' E}

public lemma pool_subset (a : E ⊆ V) : pool c F U V E ⊆ source c U E := by
  rintro _ ⟨_,_,t,_,v⟩
  exact t.source_sub a v

namespace Routes

public lemma disjoint (c : ℂ) (F : ℂ → ℂ) (U V : Set ℂ) :
    (routes c F U V).PairwiseDisjoint id := by
  rintro _ ⟨k,g,p,_,rfl,_⟩ _ ⟨j,f,q,_,rfl,_⟩ n
  exact Set.disjoint_left.mpr fun _ a b ↦ n (EqOn.image_eq (p.agree q a b))

public instance countable (c : ℂ) (F : ℂ → ℂ) (U V : Set ℂ) :
    Countable ↑(routes c F U V) := by
  apply countable_coe_iff.mpr
  apply (disjoint c F U V).countable_of_isOpen
  · rintro _ ⟨_,_,p,_,rfl,_⟩
    exact p.image_open p.opened Subset.rfl
  rintro _ ⟨_,_,_,_,rfl,t⟩
  exact t.image _

@[expose] public noncomputable def fn (D : ↑(routes c F U V)) : ℂ → ℂ := D.property.choose_spec.choose

public lemma spec (D : ↑(routes c F U V)) :
    Trip c U V D.property.choose (fn D) ∧ Flat F (fn D) V ∧ D.val = fn D '' V ∧ V.Nonempty :=
  D.property.choose_spec.choose_spec

public lemma iUnion (a : E ⊆ V) (c : ℂ) (F : ℂ → ℂ) (U : Set ℂ) :
    pool c F U V E = ⋃ D : ↑(routes c F U V), fn D '' E := by
  apply Subset.antisymm
  · rintro _ ⟨k,g,p,t,z,m,rfl⟩
    let D : ↑(routes c F U V) := ⟨g '' V,k,g,p,t,rfl,z,a m⟩
    have w : g z ∈ D.val := mem_image_of_mem _ (a m)
    have v : g z ∈ fn D '' V := (spec D).2.2.1 ▸ w
    exact mem_iUnion.mpr ⟨D,z,m,((spec D).1.agree p v (mem_image_of_mem _ (a m))) (a m)⟩
  exact iUnion_subset fun D _ m ↦ ⟨_,_,(spec D).1,(spec D).2.1,m⟩

public lemma total (q : IsOpen E) (a : E ⊆ V) (c : ℂ) (i : IntegrableOn F U) :
    HasSum (fun D : ↑(routes c F U V) ↦ ∫ z in fn D '' E, ‖F z‖)
      (∫ z in pool c F U V E, ‖F z‖) := by
  have r (D : ↑(routes c F U V)) : fn D '' E ⊆ D.val := by
    rw [(spec D).2.2.1]
    exact image_mono a
  have b : Pairwise (Function.onFun Disjoint (fun D : ↑(routes c F U V) ↦ fn D '' E)) := by
    intro D D' n
    exact ((disjoint c F U V) D.property D'.property (fun e ↦ n (Subtype.ext e))).mono (r D) (r D')
  rw [iUnion a]
  exact hasSum_integral_iUnion (fun D ↦ ((spec D).1.image_open q a).measurableSet) b
    (i.mono_set (iUnion_subset fun D ↦ ((spec D).1.start.mono_left a).image_subset)).norm

end Routes

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
