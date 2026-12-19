module

public import MandelbrotArea.SurgeryFlightPressureCofinal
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
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Arbitrarily many uniformly separated strong charts under failure of coverage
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

public theorem many (s : InfiniteReturns c) (h : ¬Ample c) (b : 1 ≤ B) (N : ℕ) :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ ∀ {k : ℕ}, ‖critical k c‖ < r → Shielded c k B →
      ∃ I : Finset ℕ, I.card = N ∧ ∀ n ∈ I, ∃ G p v, Marker c k n G p v K := by
  induction N with
  | zero =>
    exact ⟨1,1,le_rfl,one_pos,fun _ _ ↦ ⟨∅,rfl,by simp⟩⟩
  | succ N ih =>
    obtain ⟨A,t,a,d,F⟩ := ih
    obtain ⟨K,r,l,p,V⟩ := cofinal s h b a
    refine ⟨max A K,min t r,a.trans (le_max_left _ _),lt_min d p,?_⟩
    intro k q y
    obtain ⟨I,j,H⟩ := F (lt_min_iff.mp q).1 y
    obtain ⟨n,G,u,v,M,R⟩ := V (lt_min_iff.mp q).2 y
    have U : n ∉ I := by
      intro e
      obtain ⟨_,_,_,m⟩ := H _ e
      exact (R n m.close).false
    refine ⟨insert n I,by rw [Finset.card_insert_of_notMem U,j],?_⟩
    intro i w
    rcases Finset.mem_insert.mp w with rfl|o
    · exact ⟨_,_,_,M.mono (le_max_right _ _)⟩
    obtain ⟨_,_,_,Z⟩ := H _ o
    exact ⟨_,_,_,Z.mono (le_max_left _ _)⟩

public theorem supply (s : InfiniteReturns c) (h : ¬Ample c) (b : 1 ≤ B) (N : ℕ) :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ ∀ {k : ℕ}, ‖critical k c‖ < r → Shielded c k B →
      ∃ (n : Fin N → ℕ) (Y : Fin N → ℂ → ℂ) (p v : Fin N → ℂ),
      (∀ i, Marker c k (n i) (Y i) (p i) (v i) K) ∧
      ∀ i j, i ≠ j → 1 ≤ 4*K*dist (Y i 0) (Y j 0) := by
  obtain ⟨K,r,l,p,F⟩ := many s h b N
  refine ⟨K,r,l,p,?_⟩
  intro k t W
  obtain ⟨I,j,H⟩ := F t W
  let n : Fin N ≃ I := (Fintype.equivFinOfCardEq
    (show Fintype.card I = N by rw [Fintype.card_coe,j])).symm
  choose Y p v D using fun i ↦ H (n i) (n i).property
  refine ⟨fun i ↦ n i,Y,p,v,D,?_⟩
  intro i j d
  have U : (n i).val ≠ (n j).val := fun e ↦ d (n.injective (Subtype.ext e))
  rcases lt_or_gt_of_ne U with y|y
  · exact (D j).apart s (D i) y
  rw [dist_comm]
  exact (D i).apart s (D j) y

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
