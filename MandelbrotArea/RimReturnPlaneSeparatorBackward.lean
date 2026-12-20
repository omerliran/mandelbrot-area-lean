module

public import MandelbrotArea.RimReturnPlaneSeparatorIterate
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
# A backward interval measured in strong periods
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale

/-- The minimum visit in the list supplies a single usable period. -/
public lemma SumWindow.shortest (w : SumWindow c N k i T θ) :
    ∃ m ≤ i, ‖critical m c‖ ≤ T*‖critical k c‖ ∧ θ ≤ ‖dyn c (m+1)‖ ∧
        N*(m+1)+i ≤ k := by
  obtain ⟨ms,l,o,F,j,a,d⟩ := w.pieces
  let u : Finset ℕ := ms.toFinset
  have q : j ∈ u := List.mem_toFinset.mpr a
  have p : u.Nonempty := ⟨j,q⟩
  let m := u.min' p
  have r : m ∈ ms := List.mem_toFinset.mp (Finset.min'_mem u p)
  refine ⟨m,(Finset.min'_le _ _ q).trans d,(F _ r).1,(F _ r).2,?_⟩
  have A (us : List ℕ) (h : ∀ x ∈ us, m ≤ x) :
      us.length*(m+1) ≤ (us.map Nat.succ).sum := by
    induction us with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (Nat.succ_le_succ (h x (by simp)))
        (ih fun y e ↦ h y (List.mem_cons_of_mem x e))
  rw [← l,← o]
  exact Nat.add_le_add_right (A ms (fun x e ↦
    Finset.min'_le u x (List.mem_toFinset.mpr e))) _

/-- Even allowing a cutoff N times a short strong period
before the terminal return gives vanishing relative gain. -/
public theorem backward (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (N : ℕ) :
    ∃ T θ : ℝ, 1 ≤ T ∧ 0 < θ ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ k : ℕ in atTop, Shielded c k B →
        ∃ m, ‖critical m c‖ ≤ T*‖critical k c‖ ∧ θ ≤ ‖dyn c (m+1)‖ ∧
          (N+1)*(m+1)+m ≤ k ∧
          proximity c (k-(N+1)*(m+1)) < (1+δ)*proximity c k := by
  obtain ⟨T,θ,t,p,H⟩ := sum_windows s f b N
  refine ⟨T,θ,t,p,?_⟩
  intro δ a
  filter_upwards [H _ a] with k g h
  obtain ⟨i,w,Z⟩ := g h
  obtain ⟨m,e,u,v,y⟩ := w.shortest
  exact ⟨m,u,v,by omega,(proximity_mono c (by omega)).trans_lt Z⟩

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
