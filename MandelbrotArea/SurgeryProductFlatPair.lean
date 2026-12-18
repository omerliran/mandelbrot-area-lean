module

public import MandelbrotArea.SurgeryProductFlatMass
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
# Either one short pair pays the cost or the multiplier is arbitrarily close to one
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductFlat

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
open ShortLift MassLift LocalCubic.Target

@[expose] public def Twins (c y : ℂ) (n m : ℕ) (T B : ℝ) :=
  ∃ i j, i < j ∧ j < n ∧ j-i < m ∧
    dist (critical i c) y ≤ T ∧ dist (critical j c) y ≤ T ∧
    B*‖mulAt c (critical i c) (j-i)-1‖ < 1

public lemma bound (s : c ∉ attracting) (b : 1 ≤ B) (l : n ≤ q*m)
    (p : 0 < D) (v : ∀ i < n, dist (critical i c) y ≤ T → D ≤ ‖dyn c i‖)
    (h : ¬Twins c y n m T B) :
    spend c y T n ≤ 2*price q B / D := by
  let f := fun i ↦ dist (critical i c) y ≤ T
  let I := (Finset.range n).filter f
  have z (i) (u : i ∈ I) : i < n ∧ dist (critical i c) y ≤ T := by
    obtain ⟨w,a⟩ := Finset.mem_filter.mp u
    exact ⟨Finset.mem_range.mp w,a⟩
  have q' : spend c y T n = ∑ i ∈ I, ‖dyn c i‖⁻¹ := by
    rw [spend,show I = (Finset.range n).filter f from rfl,Finset.sum_filter]
    rfl
  rw [q']
  refine mass s b (fun i k ↦ (z i k).1.trans_le l) ?_ p
    (fun i k ↦ v i (z i k).1 (z i k).2)
  intro i a j w g e
  by_contra! Y
  exact h ⟨_,_,g,(z j w).1,e,(z i a).2,(z j w).2,LocalCubic.Target.multiplier g Y⟩

public theorem pair (s : c ∉ attracting) (b : 1 ≤ B) (l : n ≤ q*m)
    (p : 0 < r) (a : 0 < A)
    (h : 2*price q B*A*‖critical k c‖^2 < r*spend c y T n) :
    (∃ i < n, dist (critical i c) y ≤ T ∧ A*(‖critical k c‖^2*‖dyn c i‖) < r) ∨
      Twins c y n m T B := by
  by_contra! e
  have u := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s k))
  have w := div_pos p (mul_pos a u)
  have f := ProductFlat.bound s b l w (fun i l d ↦
    (div_le_iff₀ (mul_pos a u)).mpr (by linarith only [e.1 i l d])) e.2
  rw [div_div_eq_mul_div,le_div_iff₀ p] at f
  linarith only [h,f]

end ProductFlat

end
end MandelbrotArea.Periods.Surgery
