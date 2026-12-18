module

public import MandelbrotArea.RimReturnGapRingOrdered
public import MandelbrotArea.LandingSlope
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
# Uniform derivative estimates at strict suffix records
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
namespace RootRing
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma Suffix.passage (z : Suffix c k i 1) (l : i < k)
    (p : 10^60 * ‖critical k c‖ < ‖critical i c‖) :
    Passage c (critical i c) (k-(i+1)) (‖critical i c‖/10^60) := by
  have t : 0 < ‖critical i c‖ := lt_of_le_of_lt (by positivity) p
  have v : 10^60 * (‖critical i c‖/10^60) = ‖critical i c‖ := by field_simp
  have a : quad c (critical i c) = (quad c)^[i+1] c := by
    rw [critical_eq,iterate_succ_apply']
  refine ⟨by positivity,v.ge,?_,?_⟩
  · intro j m
    rw [v,a,← iterate_add_apply,← critical_eq]
    simpa only [one_mul] using (z (j+(i+1)) (by omega) (by omega)).le
  rw [a,← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq]
  linarith only [p]

public theorem Suffix.derivative (z : Suffix c k i 1) (s : NoShort c k) (l : i < k)
    (p : 10^60 * ‖critical k c‖ < ‖critical i c‖) :
    2*‖dyn c i‖ ≤ 10^60 * ‖dyn c k‖ := by
  have e := ((z.passage l p).bound (s.weaken (by omega))).1
  rw [show quad c (critical i c) = critical (i+1) c by
    rw [critical_eq,critical_eq,iterate_succ_apply']] at e
  have v := dyn_add c (i+1) (k-(i+1))
  rw [Nat.sub_add_cancel l,(state c _ _).2.deriv] at v
  rw [v,norm_mul,Rescaling.critical_step]
  change 2 * ‖dyn c i‖ ≤ 10^60 * (‖mulAt c (critical (i+1) c) (k-(i+1))‖ *
    (2 * ‖critical i c‖ * ‖dyn c i‖))
  linarith only [mul_le_mul_of_nonneg_right e (norm_nonneg (dyn c i))]

public theorem Suffix.uniform (z : Suffix c k i 1) (s : NoShort c k) (l : i < k)
    (h : Guided c n k L η) :
    L*‖dyn c i‖ ≤ 2*10^60*stretch (1-η)^2 := by
  have y := stretch_one h.small h.one
  have p := h.pos
  rcases lt_or_ge (10^60 * ‖critical k c‖) ‖critical i c‖ with v|v
  · have e := h.upper
    rw [Rescaling.critical_step] at e
    linarith only [e,mul_le_mul_of_nonneg_right (h.earlier _ le_rfl) (norm_nonneg (dyn c k)),
      mul_le_mul_of_nonneg_left (z.derivative s l v) p.le,sq_nonneg (stretch (1-η))]
  have J : ‖critical i c‖ ≤ 10^60 * (stretch (1-η)^2*L) :=
    v.trans (mul_le_mul_of_nonneg_left (h.size.trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ y (by norm_num : 2 ≠ 0)) p.le)) (by positivity))
  have E := h.earlier_width (l.trans h.short)
  rw [Rescaling.critical_step] at E
  apply le_of_mul_le_mul_left _ (mul_pos (p.trans_le (h.earlier i l.le)) p)
  linarith only [E,mul_le_mul_of_nonneg_left J (norm_nonneg (critical i c))]

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
