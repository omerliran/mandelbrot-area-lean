module

public import MandelbrotArea.RescalePowerFlat
public import MandelbrotArea.SolidRoots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A plane map equal to the identity at infinity is onto
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Motion
variable {S D : Set ℂ}

public lemma odd_root (p : 0 < R) (u : Continuous g)
    (h : ∀ z ∈ sphere (0:ℂ) R, g z ^ 2 = z ^ 2) (e : ∀ z, g (-z) = g z) :
    False := by
  have c := isPreconnected_sphere (by simp : 1 < Module.rank ℝ ℂ) 0 R
  have z : (R : ℂ) ∈ sphere (0:ℂ) R := by
    simp [Real.norm_eq_abs, abs_of_pos p]
  have t : -(R : ℂ) ∈ sphere (0:ℂ) R := by
    simp [Real.norm_eq_abs, abs_of_pos p]
  have a (v : ℂ) (l : v ∈ sphere (0:ℂ) R) (q : v = -v) : False := by
    have j : v = 0 := by linear_combination q / 2
    subst v
    simp at l
    exact p.ne l
  have d := isPreconnected_iff_subset_of_disjoint_closed.mp c {x | g x = x}
    {x | g x = -x} (isClosed_eq u continuous_id) (isClosed_eq u continuous_id.neg)
    (fun x hx ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (h x hx)) (eq_empty_of_forall_notMem
      fun v hv ↦ a v hv.1 ((Eq.symm hv.2.1).trans hv.2.2))
  rcases d with d|d
  · exact a _ z ((Eq.symm (d z)).trans ((e _).symm.trans (d t)))
  · exact a _ z (by simpa only [neg_neg] using
      ((Eq.symm (d t : g (-(R:ℂ)) = - -(R:ℂ))).trans ((e _).trans (d z))))

public lemma onto (u : Continuous f) (h : ∀ x, B ≤ dist x y → f x = x) :
    ∃ z, f z = y := by
  by_contra! m
  let F : C(ℂ,ℂ) := ⟨fun x ↦ f x - y,u.sub continuous_const⟩
  obtain ⟨z,v⟩ := IsAlgClosed.exists_pow_nat_eq (F 0) (by decide : 0 < 2)
  obtain ⟨G,⟨_,l⟩,_⟩ := (isCoveringMapOn_npow 2 (𝕜:=ℂ) (by norm_num)
    ).existsUnique_continuousMap_lifts F (a₀:=0) (e₀:=z) v (fun x ↦ sub_ne_zero.mpr (m x))
  let R := |B| + 1
  have q : B ≤ R ^ 2 := by
    dsimp [R]
    nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg |B|]
  refine odd_root (R:=R) (by unfold R; positivity)
    (g:=fun x ↦ G (y+x^2)) (G.continuous.comp
      (continuous_const.add (continuous_id.pow 2))) ?_ (fun x ↦ by simp)
  intro x b
  have j : (G (y+x^2)) ^ 2 = f (y+x^2) - y := congrFun l _
  rw [h _ (by rwa [dist_eq_norm,add_sub_cancel_left,norm_pow,
    show ‖x‖ = R by simpa using b]),add_sub_cancel_left] at j
  exact j

end Motion

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
