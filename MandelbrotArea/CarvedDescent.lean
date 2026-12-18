module

public import MandelbrotArea.CarvedTrace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The conformal radii cannot all be lost
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

@[expose] public def Expensive (c : ℂ) (R τ C : ℝ) (n : ℕ) :=
  ∀ i ≤ n, ∀ f g v, Visit c R τ i f g v → limit C ≤ τ*R*‖dyn c i‖

@[expose] public def Stage (c : ℂ) (R τ C : ℝ) (n : ℕ) (S : Set ℂ) (i : ℕ) :=
  ∃ B f g, Account c R τ i B ∧ Balance R C B f ∧ Chart c R i f g ∧
    trace c S n i ⊆ g '' disk

public lemma Stage.clear (x : Stage c R τ C n S i)
    (d : Budget C) (s : First c R τ n S) (q : τ ≤ 1/8)
    (t : Expensive c R τ C n) (l : i ≤ n) :
    ∃ B f g, Account c R τ (i+1) B ∧ Balance R C B f ∧ Chart c R i f g ∧
      trace c S n i ⊆ g '' disk ∧ c ∉ g '' disk := by
  obtain ⟨B,f,g,b,r,h,m⟩ := x
  by_cases u : c ∈ g '' disk
  · obtain ⟨v,y,e⟩ := u
    have a := r.lower d s.pos b
    have j := visit s q l h a m y e
    have p := t _ l _ _ _ j
    obtain ⟨z,w⟩ := j.paid d s.pos s.rate p
    obtain ⟨φ,F⟩ := trim z (mem_ball_zero_iff.mp y)
    refine ⟨_,_,_,b.add w,r.next d h s.pos y e F p,h.carve F,?_,h.avoids F y e⟩
    rw [image_comp]
    exact (h.inner a m (lands s l)).trans (image_mono F.central)
  exact ⟨_,_,_,b.skip,r,h,m,u⟩

public theorem follow (d : Budget C) (s : First c R τ n S) (q : τ ≤ 1/8)
    (t : Expensive c R τ C n) (l : i ≤ n) : Stage c R τ C n S i := by
  induction i with
  | zero =>
    have y : trace c S n 0 ⊆ ball 0 R := by
      rw [trace,Nat.sub_zero]
      exact s.wide.2.2.1.image_subset
    obtain ⟨f,h,b,e⟩ := start c s.pos y
    exact ⟨0,f,f,Account.zero _ _ _,Balance.initial h s.pos e,h,b⟩
  | succ i ih =>
    obtain ⟨B,f,g,b,r,h,m,e⟩ := (ih (by omega)).clear d s q t (by omega)
    obtain ⟨φ,w,o⟩ := h.lift e (connected s _) ((steps l).mono_right m)
    exact ⟨_,_,_,b,r,w,o⟩

public theorem must_visit (d : Budget C) (s : First c R τ n S) (q : τ ≤ 1/8) :
    ∃ i ≤ n, ∃ f g v, Visit c R τ i f g v ∧ τ*R*‖dyn c i‖ < limit C := by
  by_contra! t
  obtain ⟨_,_,_,_,_,_,m,e⟩ := (follow d s q t le_rfl).clear d s q t le_rfl
  exact e (m ⟨c,s.wide.2.1,by simp⟩)

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
