module

public import MandelbrotArea.RimReturnPlaneSurvivorThin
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
# The graph of matching gaps in the two orbits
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- A lag is matched when the same orbit also hits the larger disk
that many steps before or after its endpoint. -/
@[expose] public def matched (c y z : ℂ) (n : ℕ) (R : ℝ) (d : ℕ) :=
  (quad c)^[n-d] z ∈ ball y (1024*R) ∨ (quad c)^[d] y ∈ ball y (1024*R)

@[expose] public def times (c y : ℂ) (n : ℕ) (R : ℝ) :=
  (Finset.range n).filter fun i ↦ critical i c ∈ ball y (1024*R)

variable {I J : Finset ℕ} {P₁ : ℕ → Prop}

@[expose] public def neighbors (P₁ : ℕ → Prop) (I : Finset ℕ) (i : ℕ) :=
  I.filter fun j ↦ i ≠ j ∧ P₁ (i-j+(j-i))

/-- Degeneracy at most N in the graph on I formed by the prescribed lags. -/
@[expose] public def sparse (P₁ : ℕ → Prop) (I : Finset ℕ) (N : ℕ) :=
  ∀ J ⊆ I, J.Nonempty → ∃ i ∈ J, (neighbors P₁ J i).card ≤ N

public theorem sparse.paint (h : sparse P₁ I N) :
    ∃ F : ℕ → Fin (N+1), ∀ i ∈ I, ∀ j ∈ I, i ≠ j → F i = F j → ¬P₁ (i-j+(j-i)) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases g : I.Nonempty
    · obtain ⟨i,m,b⟩ := h I Subset.rfl g
      obtain ⟨F,v⟩ := ih (I.erase i) (Finset.erase_ssubset m)
        (fun J l ↦ h J (l.trans (Finset.erase_subset _ _)))
      have M : ((neighbors P₁ I i).image F).card < (Finset.univ : Finset (Fin (N+1))).card := by
        rw [Finset.card_univ,Fintype.card_fin]
        exact Nat.lt_succ_of_le (Finset.card_image_le.trans b)
      obtain ⟨k,_,d⟩ := Finset.exists_mem_notMem_of_card_lt_card M
      let G := fun j ↦ if j=i then k else F j
      have A (j : ℕ) (a : j ∈ I) (q : i ≠ j) (p : G i = G j) (e : P₁ (i-j+(j-i))) :
          False := by
        rw [show G i = k from ite_eq_left rfl,show G j = F j from ite_eq_right q.symm] at p
        exact d (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨a,q,e⟩,p.symm⟩)
      refine ⟨G,?_⟩
      intro a u w r o E f
      by_cases l : a=i
      · subst a;exact A _ r o E f
      by_cases j : w=i
      · subst w;exact A _ u o.symm E.symm (by rwa [Nat.add_comm])
      rw [show G a = F a from ite_eq_right l,show G w = F w from ite_eq_right j] at E
      exact v a (Finset.mem_erase.mpr ⟨l,u⟩) w (Finset.mem_erase.mpr ⟨j,r⟩) o E f
    exact ⟨fun _ ↦ 0,fun i m ↦ (g ⟨i,m⟩).elim⟩

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
