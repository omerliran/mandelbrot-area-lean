module

public import MandelbrotArea.SurgeryWideFlatSquare
public import MandelbrotArea.LocalCubicTargetAlternative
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
# An early visit to the actual critical image under only early precritical clearance
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace WideFlat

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
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}

public lemma start (e : ¬LocalCubic.Target.Initial c n q α) :
    Start c (critical n c) (n/q+1) (α*‖critical n c‖) := by
  intro i l
  have j := (Nat.mul_le_mul_right q (Nat.le_of_lt_succ l)).trans (Nat.div_mul_le_self n q)
  rw [Nat.mul_comm (i+1)] at j
  exact le_of_not_gt fun f ↦ e ⟨i,j,f⟩

public lemma window_length (n : ℕ) (v : 0 < q) : n+1 ≤ q*(n/q+1) := by
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm q (n/q)]
  exact Nat.lt_div_mul_add v

public theorem alternative (s : c ∈ exceptional) (u : ¬Ample c) (p : 0 < δ)
    (a : 0 < A) (v : 0 < q) (e : 0 < ε) (g : 0 < α) (l : α ≤ 1) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ Contacts.gain c n →
      LocalCubic.Target.Initial c n q α ∨
      Return c (critical n c) (n/q+1) (α*‖critical n c‖) ε := by
  filter_upwards [gain_return s u p a q e g l] with n t
  intro y z
  exact or_iff_not_imp_left.mpr fun r ↦ t y z _ (window_length n v) (start r)

public theorem initial (s : InfiniteReturns c) (u : ¬Ample c) (p : 0 < δ)
    (a : 0 < A) (v : 0 < q) (b : 1 ≤ B) (g : 0 < α) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ Contacts.gain c n →
      Shield c (n/q) ‖critical n c‖ B → LocalCubic.Target.Initial c n q α := by
  obtain ⟨ε,e,H⟩ := no_return b (lt_min g one_pos) (min_le_right _ _)
  filter_upwards [alternative s.exceptional_mem u p a v e (lt_min g one_pos)
    (min_le_right _ _)] with n t
  intro y z h
  obtain ⟨i,r,f⟩ := (t y z).resolve_right (H s
    (norm_pos_iff.mpr (LocalSize.no_zero s.exceptional_mem.2 n)) h)
  exact ⟨i,r,f.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩

public theorem weak (v : 0 < q) (b : 1 ≤ B) (g : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c →
      ‖dyn c (n+1)‖ ≤ η → Shield c (n/q) ‖critical n c‖ B →
        LocalCubic.Target.Initial c n q α := by
  let d := min α 1
  have o : 0 < d := lt_min g one_pos
  have z : d ≤ 1 := min_le_right _ _
  obtain ⟨ε,e,H⟩ := no_return b o z
  obtain ⟨C,p,F⟩ := weak_return q e
  refine ⟨d/10000000000/C,by positivity,?_⟩
  intro c n s i h
  have a := norm_pos_iff.mpr (LocalSize.no_zero s.exceptional_mem.2 n)
  by_contra u
  have r : ¬LocalCubic.Target.Initial c n q d :=
    fun ⟨j,l,f⟩ ↦ u ⟨j,l,f.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) a.le)⟩
  apply H s a h
  refine F (no_short_of_out s.exceptional_mem.2 _) (r:=d*‖critical n c‖/10000000000)
    (by positivity) (by linarith only [mul_le_of_le_one_left a.le z,a]) (le_of_eq (by ring))
    (by rw [dist_self,mul_zero]; positivity) (Nat.succ_pos _) (window_length n v) (start r) ?_
  rw [le_div_iff₀ p] at i
  linarith only [mul_le_mul_of_nonneg_right i a.le]

end WideFlat

end
end MandelbrotArea.Periods.Surgery
