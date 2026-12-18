module

public import MandelbrotArea.SurgeryShortLiftIsolation
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# A short second index or a pair of nearby visits separated by a short time
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShortLift

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct

public theorem obstruction (p : 0 < δ) (a : 0 < A) (q : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {B : ℝ}, c ∈ exceptional → ¬Ample c → 0 < B →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → δ ≤ Contacts.gain c n →
        ∀ m, 0 < m → n ≤ q*m → ¬ Test c n m A C := by
  obtain ⟨K,k,t⟩ := Rescaling.forced_marked p
  obtain ⟨C,M,l,o,h⟩ := isolated (travelCost δ) k a q
  refine ⟨C,l,?_⟩
  intro c B s u b
  filter_upwards [t s u b o] with n v
  intro g w m x y V
  obtain ⟨R,r,D,e,z,m',X⟩ := v g w
  exact h s.2 x y V z m' e X

public theorem coverage (s : c ∈ exceptional) (p : 0 < δ) (a : 0 < A) (b : 0 < B)
    (h : ∀ C : ℝ, 1 ≤ C → ∃ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ B ∧ δ ≤ Contacts.gain c n ∧
      ∃ m, 0 < m ∧ n ≤ q*m ∧ Test c n m A C) : Ample c := by
  by_contra f
  obtain ⟨C,l,H⟩ := obstruction p a q
  obtain ⟨_,⟨t,g,m,u,v,x⟩,w⟩ := ((h C l).and_eventually (H s f b)).exists
  exact w t g m u v x

@[expose] public def Short (c : ℂ) (n q : ℕ) (A C : ℝ) :=
  ∃ i < n, Near c n i C ∧ ∃ j, q*(j+1) ≤ n ∧ ∀ y ∈ zeros c n,
    A*(‖critical j c‖^2*‖dyn c i‖) < dist y c * ‖dyn c n‖

@[expose] public def Pair (c : ℂ) (n q : ℕ) (C : ℝ) :=
  ∃ i j, i < j ∧ j < n ∧ q*(j-i) ≤ n ∧ Near c n i C ∧ Near c n j C ∧
    ‖dyn c j‖ < 2*‖dyn c i‖

public theorem alternative (p : 0 < δ) (a : 0 < A) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {B : ℝ}, c ∈ exceptional → ¬Ample c → 0 < B →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → δ ≤ Contacts.gain c n →
        Short c n q A C ∨ Pair c n q C := by
  obtain ⟨C,t,H⟩ := obstruction p a (2*q)
  refine ⟨C,t,?_⟩
  intro c B s f b
  filter_upwards [H s f b,eventually_ge_atTop (2*q)] with n X l
  intro e g
  let m := n/(2*q)+1
  have v : 0 < 2*q := by omega
  have d : n ≤ 2*q*m := (Nat.lt_mul_div_succ n v).le
  have w : q*m ≤ n := by
    have j := Nat.mul_div_le n (2*q)
    rw [Nat.mul_assoc] at j
    unfold m
    rw [Nat.mul_succ]
    omega
  have Y := X e g m (Nat.succ_pos _) d
  by_contra! z
  apply Y
  constructor
  · intro i l h k y
    by_contra! E
    exact z.1 ⟨i,l,h,k,(Nat.mul_le_mul_left q y).trans w,E⟩
  intro i j r x y h k
  by_contra! E
  exact z.2 ⟨i,j,r,x,(Nat.mul_le_mul_left q (show j-i ≤ m by omega)).trans w,h,k,E⟩

end ShortLift

end
end MandelbrotArea.Periods.Surgery
