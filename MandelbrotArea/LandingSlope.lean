module

public import MandelbrotArea.LandingSize
public import MandelbrotArea.RamifiedSmall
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
# Derivative estimates at both endpoints of a landing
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


public lemma slope_est :
    64 * R ≤ ‖mulAt c (quad c x) m‖ * ‖deriv g 0‖ ∧
    ‖mulAt c (quad c x) m‖ * ‖deriv g 0‖ ≤ 4096 * R := by
  have e := h.chart.slope h.mem
  rw [h.meet] at e
  obtain ⟨p,q⟩ := near_slope h.chart.target h.inner
  obtain ⟨r,s⟩ := near_slope h.chart.source h.inner
  have b := origin_bound h.chart.target h.chart.bound h.chart.base
  constructor <;> linarith only [h.depth,b,e,p,q,
    mul_le_mul_of_nonneg_left r (norm_nonneg (mulAt c (quad c x) m)),
    mul_le_mul_of_nonneg_left s (norm_nonneg (mulAt c (quad c x) m))]

public lemma compare :
    ‖mulAt c (g 0) m‖ ≤ 4 * ‖mulAt c (quad c x) m‖ := by
  have e := h.chart.slope h.mem
  rw [h.meet] at e
  have a := h.chart.slope Charts.center_mem
  have d : 0 < ‖deriv g 0‖ := norm_pos_iff.mpr
    (h.chart.source.inj.deriv_ne_zero isOpen_ball Charts.center_mem
      (h.chart.source.ana _ Charts.center_mem))
  apply le_of_mul_le_mul_right _ d
  linarith only [e,a,(near_slope h.chart.target h.inner).1,
    mul_le_mul_of_nonneg_left (near_slope h.chart.source h.inner).2
      (norm_nonneg (mulAt c (quad c x) m))]

omit h in
public lemma root_weight (a : quad c z = g 0) :
    ‖mulAt c z (m+1)‖ = 2 * ‖z‖ * ‖mulAt c (g 0) m‖ := by
  have d := (state c (quad c z) m).2.comp z (quad_deriv c z)
  have e : mulAt c z (m+1) = mulAt c (quad c z) m * (2*z) :=
    (state c z (m+1)).2.unique d
  rw [e,a,norm_mul,norm_mul,Complex.norm_two,mul_comm]

public lemma floor (p : Passage c x m R) (s : c ∉ test (m+1)) :
    1 ≤ 10^120 * (R * ‖mulAt c (quad c x) m‖) := by
  apply le_of_mul_le_mul_left _ p.pos
  linarith only [h.slope_est.1,mul_le_mul_of_nonneg_left (h.bounded p s).2
      (norm_nonneg (mulAt c (quad c x) m)),p.pos]

public theorem slow (p : Passage c x m R) (s : c ∉ test (m+1))
    (a : quad c z = g 0) :
    Slow c z (m+1) (24 * 10^60 * (R * ‖mulAt c (quad c x) m‖)) 12 := by
  obtain ⟨w,k⟩ := h.orbit p s a
  refine ⟨w,k,?_⟩
  rw [root_weight a]
  have u := mul_le_mul_of_nonneg_left (h.small p s a) (by norm_num : (0:ℝ) ≤ 2)
  exact (mul_le_mul u h.compare (norm_nonneg _) ((by positivity : 0 ≤ 2 * ‖z‖).trans u)).trans
    (by apply le_of_eq;ring)

end View

public theorem Passage.bound (p : Passage c x m R) (s : NoShort c (m+1)) :
    1 ≤ 10^120 * (R * ‖mulAt c (quad c x) m‖) ∧
    ∃ z, ‖z‖ ≤ 3*10^60*R ∧
      Slow c z (m+1) (24*10^60 * (R * ‖mulAt c (quad c x) m‖)) 12 := by
  obtain ⟨f,g,v,h⟩ := p.view (s.weaken (Nat.le_succ _))
  obtain ⟨z,a⟩ := Ramified.root c (g 0)
  have d := s _ le_rfl
  exact ⟨h.floor p d,z,h.small p d a,h.slow p d a⟩

end Landing

end
end MandelbrotArea.Periods.Ramified
