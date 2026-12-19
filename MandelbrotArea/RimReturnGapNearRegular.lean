module

public import MandelbrotArea.RimReturnGapNearSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Arithmetic progressions among the periods of nearby centers
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace NearlyNeutral
variable {N : ℕ}

public lemma retain (s : c ∉ attracting) (e : 0 < ε) {V : Finset ℕ}
    (d : (∑ i ∈ V, Contacts.gain c i) < ε) (u : ∀ i ∈ I, l < i) :
    ∃ W : Finset ℕ, W ⊆ I ∧
      (∑ i ∈ I, Contacts.gain c i) - 2*ε < (∑ i ∈ W, Contacts.gain c i) ∧
      ∀ i ∈ W, i ∉ V ∧ 0 < Contacts.gain c i ∧ (1+ε)*proximity c i < proximity c l := by
  let A := fun i ↦ proximity c l ≤ (1+ε)*proximity c i
  let J := I.filter (fun i ↦ ¬ A i)
  let S := J.filter (fun i ↦ i ∉ V)
  let W := S.filter (fun i ↦ 0 < Contacts.gain c i)
  have M : (∑ i ∈ I.filter A, Contacts.gain c i) ≤ ε := by
    apply early (l:=l) s e.le
    intro i r
    obtain ⟨p,q⟩ := Finset.mem_filter.mp r
    exact ⟨u _ p,q⟩
  have U : (∑ i ∈ J.filter (fun i ↦ i ∈ V), Contacts.gain c i) < ε := by
    apply lt_of_le_of_lt _ d
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ m ↦ (Finset.mem_filter.mp m).2) (fun i _ _ ↦ gain_nonneg s i)
  have C : (∑ i ∈ W, Contacts.gain c i) = (∑ i ∈ S, Contacts.gain c i) :=
    Finset.sum_filter_of_ne (fun i _ x ↦ (gain_nonneg s i).lt_of_ne x.symm)
  have F : W ⊆ S := Finset.filter_subset _ _
  have D : S ⊆ J := Finset.filter_subset _ _
  refine ⟨W,(F.trans D).trans (Finset.filter_subset _ _),?_,fun i r ↦ ?_⟩
  · rw [C,← Finset.sum_filter_add_sum_filter_not I A]
    have Z := Finset.sum_filter_add_sum_filter_not J (fun i ↦ i ∈ V) (Contacts.gain c)
    change _ + (∑ i ∈ S, Contacts.gain c i) = _ at Z
    unfold J at Z U
    linarith only [M,U,Z]
  exact ⟨(Finset.mem_filter.mp (F r)).2,(Finset.mem_filter.mp r).2,
    lt_of_not_ge (Finset.mem_filter.mp (D (F r))).2⟩

public theorem regular (s : InfiniteReturns c) (f : ¬Ample c)
    (w : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε) (u : ℕ) :
    ∀ᶠ k in atTop, Shielded c k B →
      ∃ j : ℕ, 0 < j ∧ (u+1)*j ≤ k+1 ∧
      ∀ l : ℕ, ∀ I : Finset ℕ, (∀ i ∈ I, l < i ∧ i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖) →
        ∃ W : Finset ℕ, W ⊆ I ∧
          (∑ i ∈ I, Contacts.gain c i) - 2*ε < (∑ i ∈ W, Contacts.gain c i) ∧
          ∀ i ∈ W, 0 < Contacts.gain c i ∧ ∀ m : ℕ, m*j ≤ l+1 → i+m*j ≤ 2*(l+1) →
            ∃ G : ↑components, Periods.period G = i+m*j+1 ∧
              dist c (central G).val < (1+ε)*proximity c i := by
  filter_upwards [progression_gain s f w t e e u] with k F h
  obtain ⟨j,p,v,V,Q,D⟩ := F h
  refine ⟨j,p,v,fun l I Y ↦ ?_⟩
  obtain ⟨W,z,r,U⟩ := retain (l:=l) s.exceptional_mem.2 e Q (fun i a ↦ (Y i a).1)
  refine ⟨W,z,r,?_⟩
  intro i a
  obtain ⟨x,g,R⟩ := U i a
  refine ⟨g,?_⟩
  intro m q b
  by_cases y : 0 < m
  · obtain ⟨_,i₀,T₀⟩ := Y i (z a)
    obtain ⟨G,_,_,L,E⟩ := (D i i₀ T₀ x).at_gain s.exceptional_mem.2 g y q R.le
    exact ⟨G,E b,L⟩
  refine ⟨Contacts.closest c i,by rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt y),
    zero_mul,add_zero,(gap_at_gain s.exceptional_mem.2 g).1],?_⟩
  change proximity c i < _
  linarith only [mul_pos e (proximity_pos s.exceptional_mem.2 i)]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
