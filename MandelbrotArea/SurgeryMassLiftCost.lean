module

public import MandelbrotArea.SurgeryShortLiftGain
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
# A single inverse derivative sum for nearby visits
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

@[expose] public def charge (c y : ℂ) (T : ℝ) (i : ℕ) :=
  if dist (critical i c) y ≤ T then ‖dyn c i‖⁻¹ else 0

@[expose] public def spend (c y : ℂ) (T : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, charge c y T i

public lemma charge_nonneg (c y : ℂ) (T : ℝ) (i : ℕ) :
    0 ≤ charge c y T i := by
  unfold charge
  split <;> positivity

public lemma nonneg (c y : ℂ) (T : ℝ) (n : ℕ) : 0 ≤ spend c y T n :=
  Finset.sum_nonneg fun _ _ ↦ charge_nonneg _ _ _ _

public lemma mono (l : i ≤ j) : spend c y T i ≤ spend c y T j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
    fun _ _ _ ↦ charge_nonneg _ _ _ _

public lemma add (c y : ℂ) (T : ℝ) (i : ℕ) :
    spend c y T (i+1) = spend c y T i + charge c y T i :=
  Finset.sum_range_succ _ _

public lemma center (d : dist x y + L ≤ T) : spend c x L n ≤ spend c y T n := by
  apply Finset.sum_le_sum
  intro i _
  by_cases p : dist (critical i c) x ≤ L
  · have t : dist (critical i c) y ≤ T := by
      linarith only [p,d,dist_triangle (critical i c) x y]
    simp [charge,p,t]
  rw [show charge c x L i = 0 by simp [charge,p]]
  exact charge_nonneg _ _ _ _

public structure Paid (c y : ℂ) (n m : ℕ) (A L : ℝ) : Prop where
  pos : 0 < A
  clear : ∀ k < m, 4*L < A*‖critical k c‖^2
  total : 4*A*spend c y L n ≤ 1

public lemma Paid.floor (h : Paid c y n m A L) (s : c ∉ attracting)
    (l : i < n) (v : dist (critical i c) y < L) : 4*A ≤ ‖dyn c i‖ := by
  have b := h.pos
  have f : ‖dyn c i‖⁻¹ ≤ spend c y L n := by
    apply le_trans _ (mono (show i+1 ≤ n from l))
    rw [add,charge,ite_eq_left v.le]
    exact le_add_of_nonneg_left (nonneg _ _ _ _)
  have a := (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 4*A)).trans h.total
  rw [← div_eq_mul_inv,div_le_one (norm_pos_iff.mpr (no_short_of_out s i).nonzero)] at a
  exact a

end MassLift

end
end MandelbrotArea.Periods.Surgery
