module

public import MandelbrotArea.SurgeryMassLiftIsolation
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
# Late gains force a large nearby inverse derivative sum against an early return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MassLift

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
open ShortLift

public theorem obstruction (p : 0 < δ) (a : 0 < A) (q : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {B : ℝ}, c ∈ exceptional → ¬Ample c → 0 < B →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → δ ≤ Contacts.gain c n →
        ∀ m, 0 < m → n ≤ q*m → ¬ MassLift.Test c n m A C := by
  obtain ⟨K,k,t⟩ := Rescaling.forced_marked p
  obtain ⟨C,M,l,o,h⟩ := MassLift.isolated (travelCost δ) k a q
  refine ⟨C,l,?_⟩
  intro c B s u b
  filter_upwards [t s u b o] with n v
  intro g w m x y V
  obtain ⟨R,r,D,e,z,m',X⟩ := v g w
  exact h s.2 x y V z m' e X

public theorem coverage (s : c ∈ exceptional) (p : 0 < δ) (a : 0 < A) (b : 0 < B)
    (h : ∀ C : ℝ, 1 ≤ C → ∃ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ B ∧ δ ≤ Contacts.gain c n ∧
      ∃ m, 0 < m ∧ n ≤ q*m ∧ MassLift.Test c n m A C) : Ample c := by
  by_contra f
  obtain ⟨C,l,H⟩ := MassLift.obstruction p a q
  obtain ⟨_,⟨t,g,m,u,v,x⟩,w⟩ := ((h C l).and_eventually (H s f b)).exists
  exact w t g m u v x


public theorem necessary (p : 0 < δ) (a : 0 < A) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {B : ℝ}, c ∈ exceptional → ¬Ample c → 0 < B →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → δ ≤ Contacts.gain c n →
        ∃ j, q*(j+1) ≤ n ∧ ∀ y ∈ zeros c n,
          A*‖critical j c‖^2 < dist y c * ‖dyn c n‖ *
            spend c (critical n c) (C*(dist y c * ‖dyn c n‖)) n := by
  obtain ⟨C,t,H⟩ := MassLift.obstruction p a (2*q)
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
  unfold MassLift.Test at Y
  push Not at Y
  obtain ⟨j,y,E⟩ := Y
  exact ⟨j,(Nat.mul_le_mul_left q y).trans w,E⟩

end MassLift

end
end MandelbrotArea.Periods.Surgery
