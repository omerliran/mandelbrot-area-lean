module

public import MandelbrotArea.RescalePowerDisk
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

/-!
# Excluding new centers throughout any fixed multiple of a deep period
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

namespace Powers
variable {C U₀ : ℝ}

public theorem late_circle (s : c ∉ attracting) (f : ¬Ample c)
    (t : 1 ≤ T) (p : 0 < γ) :
    ∀ᶠ i in atTop, ∀ a : ℂ, critical i a = 0 →
       ¬∀ z ∈ sphere c ((1+γ)*dist a c), ‖dyn z (i+1)‖ ≤ T := by
  by_contra! h
  apply f
  apply LocalSize.local_coverage s t (show 0 < 1/γ by positivity)
  apply h.mono
  rintro i ⟨a,e,b⟩
  have v : 0 < dist a c := dist_pos.mpr fun y ↦ LocalSize.no_zero s i (y ▸ e)
  refine ⟨_,a,by positivity,mem_ball.mpr ?_,e,?_,b⟩
  · linarith only [mul_pos p v]
  rw [dist_comm,one_div,le_inv_mul_iff₀ p]
  linarith only [mul_pos p (sq_pos_of_pos v)]

public theorem barrier (k : ℕ) (p : 1 ≤ A) (v : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A →
        ∀ (a : ℂ) (i : ℕ), i < k*(n+1) → critical i a = 0 →
          proximity c n < (1+δ)*dist a c := by
  obtain ⟨γ,w,t⟩ := small_step v
  obtain ⟨B,T,b,u,F⟩ := on_circle k p w
  refine ⟨B,b,?_⟩
  intro c s f
  obtain ⟨N,l⟩ := eventually_atTop.mp (late_circle s f u w)
  filter_upwards [eventually_ge_atTop N] with n q
  intro h r a i y e
  by_contra! j
  have d := mul_le_mul_of_nonneg_right t (dist_nonneg (x:=a) (y:=c))
  have g : (1+γ)*((1+γ)*dist a c) ≤ proximity c n := by
    rw [← mul_assoc,← sq];exact d.trans j
  have V := mul_nonneg w.le (dist_nonneg (x:=a) (y:=c))
  have P : (1+γ)*dist a c ≤ proximity c n := by
    linarith only [V,g,mul_nonneg (sq_nonneg γ) (dist_nonneg (x:=a) (y:=c))]
  have m : dist a c < proximity c n := by
    by_contra! t'
    linarith only [P,t',mul_pos w ((proximity_pos s n).trans_le t')]
  have L : n < i := by
    by_contra! z
    exact gap_clear c n _ (mem_ball.mpr m) _ (Nat.lt_succ_of_le z) e
  apply l i (q.trans L.le) a e
  intro z h₀
  exact F s h r P y e z (by rw [mem_sphere.mp h₀];exact g)

end Powers

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
