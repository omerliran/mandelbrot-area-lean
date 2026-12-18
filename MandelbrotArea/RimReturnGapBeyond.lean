module

public import MandelbrotArea.RimReturnGapBlock
import Ray.Analytic.Log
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
# Extension beyond every fixed multiple of the nearest return distance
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

public lemma diminishing (s : InfiniteReturns c) (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {R}, Backward.Inverse c (critical n c) c n R →
      R < ε*‖dyn c n‖ := by
  obtain ⟨k,l,z,b,e⟩ := MandelbrotArea.Periods.Ramified.small s
    (show 0 < Real.sqrt (ε/4) by positivity)
  filter_upwards [eventually_ge_atTop k] with n a
  rintro R ⟨g,h,w⟩
  have U : quad c z ∉ g '' disk := by
    rintro ⟨x,m,d⟩
    have H := Backward.through h (Nat.sub_le n (k-1))
    apply Backward.omit_origin H (by omega)
    refine ⟨x,m,?_⟩
    rw [comp_apply,d,show n-(n-(k-1))=k-1 by omega,← iterate_succ_apply,
      show (k-1).succ=k by omega,e]
  have Q := (show Sheet g from ⟨h.ana,h.inj⟩).quarter U
  rw [w,dist_comm,quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at Q
  have V := pow_lt_pow_left₀ b (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (by positivity)] at V
  have D := h.slope origin
  rw [w] at D
  change ‖dyn c n‖*‖deriv g 0‖ = R at D
  rw [← D,mul_comm]
  exact mul_lt_mul_of_pos_right (by linarith only [Q,V]) (norm_pos_iff.mpr (s.nonzero n))

/-- If comparable landings are missing, then at every late derivative
record the inverse through c extends arbitrarily far in units of the
distance to the nearest previous critical value. -/
public theorem beyond (s : InfiniteReturns c) (h : Missing c) (a : 0 < A) (k : 0 < K) :
    ∀ᶠ n in atTop, Low c A n → ∀ {d : ℝ}, 0 < d →
      (∀ i < n, d ≤ dist (critical i c) (critical n c)) →
      Backward.Inverse c (critical n c) c n (K*d) := by
  obtain ⟨η,p,t,b⟩ := small_fraction a k
  have Y : 1 ≤ 9*stretch (1-η) := by
    have H := stretch_mono le_rfl (sub_nonneg.mpr t.le)
      (show 1-η<1 by linarith only [p])
    rw [stretch_zero] at H
    linarith only [H]
  obtain ⟨δ,r,M⟩ := excludes s h (show 0 ≤ 9*(K/η^3)+16 by positivity)
    (show 0 ≤ 16*(1024*A/η) by positivity) Y
  filter_upwards [diminishing s (show 0 < δ^2/(64*A*K) by positivity)] with n H
  intro l d q u
  by_contra U
  obtain ⟨m,_,L,v,Z,F⟩ := blocked (no_short s n) l a k p t b q u U
  have W := H (land q (critical_eq n c).symm u)
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at W
  apply M v _ F
  apply lt_of_pow_lt_pow_left₀ 2 r.le
  apply lt_of_mul_lt_mul_left _ (norm_nonneg (dyn c n))
  linarith only [Z,W]

public theorem beyond_near (s : InfiniteReturns c) (h : Missing c)
    (a : 0 < A) (k : 0 < K) :
    ∀ᶠ n in atTop, Low c A n → ∀ i, Visits.Near c n n i →
      Backward.Inverse c (critical n c) c n
        (K*dist (critical i c) (critical n c)) := by
  filter_upwards [beyond s h a k] with n f
  exact fun y _ e ↦ f y (dist_pos.mpr (Visits.different s e.1)) e.2

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
