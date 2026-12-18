module

public import MandelbrotArea.RimReturnGapCost
public import MandelbrotArea.BackwardEntry
import Ray.Koebe.Koebe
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
# An inverse over a fixed fraction of the endpoint clearance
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

public lemma Route.encloses (h : Route c y d n g)
    (p : 0 < D) (b : 4*D ≤ ‖mulAt c (g 0) n‖ * ‖deriv g 0‖) :
    Backward.Inverse c y (g 0) n D := by
  let f := (quad c)^[n] ∘ g
  have a : AnalyticOnNhd ℂ f disk := fun z m ↦
    ((Envelope.entire c n).analyticAt _).comp (h.sheet.ana _ m)
  have v : f 0 = y := h.endAt
  have u : 4*D ≤ ‖deriv f 0‖ := by
    rw [show deriv f 0 = _ from
      ((state c (g 0) n).2.comp 0 (h.sheet.ana _ origin).differentiableAt.hasDerivAt).deriv,
      norm_mul]
    exact b
  have w := koebe_quarter a h.injects
  change ball (f 0) (‖deriv f 0‖/4) ⊆ f '' disk at w
  rw [v] at w
  let F := fun z : ℂ ↦ y+(D:ℂ)*z
  have m : MapsTo F disk (f '' disk) := by
    intro z l
    apply w
    rw [mem_ball,dist_eq_norm]
    unfold F
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp l)).trans_le (by linarith only [u])
  let T := invFunOn f disk
  have A : DiskMap f (f '' disk) :=
    DiskMap.of_bij a ⟨mapsTo_image _ _,h.injects,surjOn_image _ _⟩
  have t : T y = 0 := by simpa only [v] using A.bij.invOn_invFunOn.1 origin
  refine ⟨g ∘ T ∘ F,⟨p,?_,?_⟩,?_⟩
  · intro z l
    have E : AnalyticAt ℂ F z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact (h.sheet.ana _ (invFunOn_pos (m l)).1).comp (f:=T ∘ F)
      ((A.inverse _ (m l)).comp E)
  · exact fun _ l ↦ (invFunOn_pos (m l)).2
  rw [comp_apply,comp_apply,show F 0 = y by simp [F],t]

/-- The only separation tests are on one marked orbit. Both the
parameter and the duration are arbitrary under the finite exclusion. -/
public theorem inverse (s : NoShort c n) (p : 0 < d) (r : 0 < R)
    (a : ‖y‖ + d ≤ 2*R) (e : (quad c)^[n] x = y)
    (u : ∀ j < n, R ≤ ‖(quad c)^[j] x‖ ∧ d ≤ dist ((quad c)^[j] x) y) :
    Backward.Inverse c y x n (d/(4*price)) := by
  obtain ⟨g,h,_,z,l⟩ := inverse_size s p r a e u
  have v := price_pos
  rw [← z] at l ⊢
  apply h.encloses (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [l]

public lemma radial (y : ℂ) (u : ∀ j < n, R ≤ ‖(quad c)^[j] x‖) :
    ∀ j < n, R ≤ ‖(quad c)^[j] x‖ ∧ R-‖y‖ ≤ dist ((quad c)^[j] x) y := by
  intro j m
  have k := dist_triangle ((quad c)^[j] x) y 0
  rw [dist_zero_right,dist_zero_right] at k
  exact ⟨u j m,by linarith only [k,u j m]⟩

public theorem entry_inverse (h : Backward.Clear c x n R) (r : 0 < R)
    (k : ‖(quad c)^[n] x‖ < R) (s : NoShort c n) :
    Backward.Inverse c ((quad c)^[n] x) x n ((R-‖(quad c)^[n] x‖)/(4*price)) :=
  inverse s (sub_pos.mpr k) r (by linarith only [r]) rfl (radial _ h)

public theorem entry_derivative (h : Backward.Clear c x n R) (r : 0 < R) (l : 0 < n)
    (k : ‖(quad c)^[n] x‖ < R) (s : NoShort c n) :
    R-‖(quad c)^[n] x‖ ≤ 16*price*‖x‖*‖mulAt c x n‖ := by
  have b := (entry_inverse h r k s).slope l
  rw [div_le_iff₀ (mul_pos (by norm_num) price_pos)] at b
  linarith only [b]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
