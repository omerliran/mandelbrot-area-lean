module

public import MandelbrotArea.RescaleSignedComparison
public import MandelbrotArea.RescaleFreeSamples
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
# The time span detected by the signed critical moments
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

open ReturnJet.Reciprocal
namespace Signed
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {ξ ν μ : ℂ} {C : ℝ}

open Ramified.Landing.FullPull.Gap

public theorem Budget.order (u : Budget c m T) (s : c ∉ attracting)
    (e : 4*T*(scaleCost*‖critical n c‖^2) ≤ 1) : m ≤ n := by
  obtain ⟨y,⟨j,o,l⟩,v⟩ := first_root s n
  obtain ⟨x,F⟩ := Ramified.root c y
  have r : (quad c)^[j+1] x = 0 := by rw [iterate_succ_apply,F,l]
  have V : ‖x‖^2 = dist y c := by rw [← F,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  have t := u.pos
  obtain ⟨ξ,p,w⟩ := square_reciprocal s r (T:=T) (by
    rw [V]
    exact (mul_le_mul_of_nonneg_left v (by positivity)).trans e)
  by_contra! h
  have a := o.trans_lt h
  exact a.ne (u.only_last s a.le p r w)

public theorem window (p : 0 < δ) (b : 1 ≤ B) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c → ∀ K : ℝ, 0 < K →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {T : ℝ}, Shielded c n B → Budget c m T →
        M*T*‖critical n c‖^2 ≤ 1 → ‖dyn c (m+1)‖ ≤ K →
        proximity c n < (1+δ)*proximity c (n+1+m) := by
  obtain ⟨C,h,G⟩ := free_drop p b
  let M := 4*(scaleCost+C^2)
  have a : 1 ≤ M := by unfold M; linarith only [scale_one,sq_nonneg C]
  refine ⟨M,a,?_⟩
  intro c s f K k
  filter_upwards [G s f (6*Real.sqrt K) (by positivity)] with n g
  intro m T y u v l
  have d := u.pos
  have x := one_pos.trans_le scale_one
  unfold M at v
  have q : m ≤ n := u.order s (by
    linarith only [v,show 0 ≤ C^2*T*‖critical n c‖^2 by positivity])
  by_contra! H
  obtain ⟨z,j,o,r,W,_,U⟩ := g y q H
  have t : 4*T*‖z‖^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) W 2)
      (by positivity : 0 ≤ 4*T)).trans ?_
    linarith only [v,show 0 ≤ scaleCost*T*‖critical n c‖^2 by positivity]
  obtain ⟨ξ,i,P⟩ := square_reciprocal s r t
  obtain rfl := u.only_last s o i r P
  apply U.not_ge
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt k.le]
  linarith only [(u.derivative s r t).2,l]

end Signed

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
