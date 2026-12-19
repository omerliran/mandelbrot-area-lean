module

public import MandelbrotArea.SurgeryFlightPressureExclude
public import MandelbrotArea.SourceSymmetry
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
# Connectedness of the inverse square domain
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
namespace Chart
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}

@[expose] public def region (G : ℂ → ℂ) (D : Set ℂ) :=
  (fun z : ℂ ↦ z^2) ⁻¹' (G '' D)

public lemma square_open : IsOpenMap (fun z : ℂ ↦ z^2) := by
  have a : AnalyticOnNhd ℂ (fun z : ℂ ↦ z^2) univ :=
    fun _ _ ↦ analyticAt_id.pow 2
  apply a.is_constant_or_isOpenMap.resolve_left
  rintro ⟨w,h⟩
  exact (one_ne_zero : (1:ℂ) ≠ 0) (by simpa using (h 1).trans (h 0).symm)

public lemma square_connected (u : IsPreconnected U) (m : 0 ∈ U) :
    IsPreconnected ((fun z : ℂ ↦ z^2) ⁻¹' U) := by
  intro A B a b w i j
  have o : (0:ℂ)^2 ∈ U := by simpa using m
  wlog h : (0:ℂ) ∈ A generalizing A B
  · have q := this B A b a (by rw [union_comm]; exact w) j i ((w o).resolve_left h)
    rwa [inter_comm B A] at q
  let C := A ∩ (fun z : ℂ ↦ -z) ⁻¹' A
  have l : IsOpen C := a.inter (a.preimage continuous_id'.neg)
  have k : (0:ℂ) ∈ C := ⟨h,show -(0:ℂ) ∈ A by simpa using h⟩
  have t : U ⊆ (fun z : ℂ ↦ z^2) '' C ∪ (fun z : ℂ ↦ z^2) '' B := by
    intro y q
    obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < (2:ℕ))
    have r : z^2 ∈ U := e.symm ▸ q
    have s : (-z)^2 ∈ U := by rwa [neg_sq]
    rcases w r with x|x
    · rcases w s with v|v
      · exact Or.inl ⟨z,⟨x,v⟩,e⟩
      exact Or.inr ⟨-z,v,(neg_sq z).trans e⟩
    exact Or.inr ⟨z,x,e⟩
  obtain ⟨z,q,y⟩ := j
  obtain ⟨v,p,⟨x,⟨e,g⟩,r⟩,l,d,f⟩ := u _ _ (square_open C l) (square_open _ b)
    t ⟨(0:ℂ)^2,o,0,k,rfl⟩ ⟨z^2,q,z,y,rfl⟩
  change l^2 = v at f
  have s : l^2 = x^2 := f.trans r.symm
  refine ⟨l,show l^2 ∈ U from f.symm ▸ p,?_,d⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with a|a
  · exact a.symm ▸ e
  exact a.symm ▸ (show -x ∈ A from g)

end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
