module

public import MandelbrotArea.LandingPhase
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
# Bounding the central part by the actual orbit at multiples of the period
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

open Renorm.Envelope
variable {U V : Set ℂ}

@[expose] public def Multiples (c : ℂ) (q : ℕ) (R : ℝ) :=
  ∀ m : ℕ, q ∣ m → size c m ≤ R

public lemma Multiples.of_filled (t : Level c q U V) (d : ∀ x ∈ filled ((quad c)^[q]) U,
    ‖x‖ ≤ R) : Multiples c q R := by
  intro m k
  have h : (quad c)^[m] 0 ∈ tile c q U (m%q) := t.visit m
  rw [Nat.mod_eq_zero_of_dvd k,tile_zero] at h
  exact d _ h

public lemma Multiples.central (b : Multiples c q R) (s : InfiniteReturns c)
    (t : Level c q U V) (p : x ∈ orbitSet c) (k : x ∈ filled ((quad c)^[q]) U) :
    ‖x‖ ≤ R := by
  let A (i : ℕ) : Set ℂ := tile c q U i ∩ {y | i = 0 → ‖y‖ ≤ R}
  have closed : IsClosed (⋃ i ∈ Finset.range q, A i) := by
    apply isClosed_biUnion_finset
    intro i d
    refine ((tile_family t (Finset.mem_range.mp d).le).finite.isClosed).inter ?_
    by_cases e : i = 0
    · simp only [e,forall_const]
      exact isClosed_le continuous_norm continuous_const
    · simp [e]
  have v : orbitSet c ⊆ ⋃ i ∈ Finset.range q, A i := by
    apply closure_minimal _ closed
    rintro _ ⟨n,rfl⟩
    exact mem_iUnion₂.mpr ⟨n%q,Finset.mem_range.mpr (Nat.mod_lt n t.pos),t.visit n,
      fun e ↦ b n (Nat.dvd_of_mod_eq_zero e)⟩
  obtain ⟨i,e,f,h⟩ := mem_iUnion₂.mp (v p)
  exact h ((label s t p).unique ⟨Finset.mem_range.mp e,f⟩ ⟨t.pos,by rwa [tile_zero]⟩)

namespace Flat
variable (a : Flat c)

public lemma earlier (s : InfiniteReturns c) (t : Level c q U V) (b : Multiples c q R)
    (j : ℤ) (d : R < ‖a.mark j‖) :
    ∃ n : ℕ, 0 < n ∧ n < q ∧ ‖a.mark (j-n)‖ ≤ R ∧
      a.mark (j+1) ∈ orbitSet c ∩ tile c q U ((n+1)%q) := by
  obtain ⟨n,l,f,e,h⟩ := a.phase t j
  refine ⟨n,l,lt_of_le_of_ne f ?_,b.central s t (a.post _) e,h⟩
  intro eq
  subst n
  have v : a.mark (j-q) ∈ orbitSet c ∩ tile c q U 0 :=
    ⟨a.post _,by rwa [tile_zero]⟩
  have u := label_step v q
  rw [a.action,sub_add_cancel,add_zero,Nat.mod_self,tile_zero] at u
  exact d.not_ge (b.central s t u.1 u.2)

end Flat

end Landing

end
end MandelbrotArea.Periods.Ramified
