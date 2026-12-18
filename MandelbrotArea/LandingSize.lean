module

public import MandelbrotArea.LandingPassage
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
# A small starting preimage on the same pullback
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

namespace View
variable (h : View c x m R f g v)
include h

public lemma bounded (p : Passage c x m R) (s : c ∉ test (m+1)) :
    dist (g 0) c ≤ 5*(10^60*R)^2 ∧ ‖deriv g 0‖ ≤ 20*(10^60*R)^2 := by
  obtain ⟨y,a,b⟩ := Backward.protected_point h.chart p.pos s
  have d := (h.chart.source.opposite a (mem_ball_zero_iff.mp h.mem)).trans
    (mul_le_mul_of_nonneg_right (Backward.inner_stretch h.inner) dist_nonneg)
  have e : dist (g v) c = ‖x‖^2 := by
    rw [h.meet,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  have k : dist (g v) y ≤ ‖x‖^2 + dist y c := by
    rw [dist_comm y c,← e]
    exact dist_triangle _ _ _
  have l : 1 * ‖deriv g 0‖ / 4 ≤ dist (g 0) y := by
    by_contra! j
    apply a
    exact koebe_quarter' h.chart.source.ana h.chart.source.inj
      (mem_ball.mpr (by rwa [dist_comm]))
  have q := pow_le_pow_left₀ (norm_nonneg x) p.start 2
  constructor <;> linarith only [d,b,k,l,q,dist_triangle (g 0) y c,sq_nonneg R]

public lemma small (p : Passage c x m R) (s : c ∉ test (m+1)) (a : quad c z = g 0) :
    ‖z‖ ≤ 3*10^60*R := by
  have b := (h.bounded p s).1
  rw [dist_comm,dist_eq_norm,← (square_phase m a).1] at b
  have r := p.pos
  exact le_of_sq_le_sq (by linarith only [b,sq_nonneg R]) (by positivity)

public lemma orbit (p : Passage c x m R) (s : c ∉ test (m+1)) (a : quad c z = g 0) :
    (quad c)^[m+1] z = 0 ∧ comparable c z (m+1) 12 := by
  refine ⟨by rw [iterate_succ_apply,a,h.root],?_⟩
  rintro (_|j) l
  · rw [iterate_zero_apply]
    linarith [norm_nonneg z]
  rw [iterate_succ_apply,a]
  linarith only [h.small p s a,h.guarded p j (by omega)]

end View

end Landing

end
end MandelbrotArea.Periods.Ramified
