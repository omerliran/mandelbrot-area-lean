module

public import MandelbrotArea.SpanWall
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
# An explicit inner estimate on a moving preimage
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y v w t : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

namespace Span
variable {i₀ j₀ m l k : ℕ} {u η δ θ τ ρ σ : ℝ}

public lemma pull_bound (s : c ∈ M) (p : 0 < n) (h : Pull c R n g) (v : x ∈ ball c R) :
    ‖g x‖ ≤ 4 :=
  bounded_root (parameter_bound s (regular_le p ⟨g,h,rfl⟩) v) (h.ends _ v)

public theorem half (s : c ∈ M) (p : 0 < n) (h : Pull c R n g)
    (b : 0 < R) (m : 0 < u) (l : u ≤ 1/16) (v : 8 ≤ k)
    (a : ‖g c‖ ≤ u^(4*k)) (y : dist x c ≤ R/2) :
    ‖g x‖ ≤ u^(k+2) := by
  rw [dist_comm] at y
  have d : dist c x < R := by linarith
  have z : x ∈ ball c R := mem_ball.mpr (by rwa [dist_comm])
  have f (t) (e : t ∈ ball c R) : g t ≠ 0 := h.simple_root p e
  have w (t) (e : t ∈ ball c R) : ‖g t‖ < 5 := (pull_bound s p h e).trans_lt (by norm_num)
  have j := lower_norm h.ana f w z
  have i : 1 + 2*dist c x / (R - dist c x) ≤ 3 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (sub_pos.mpr d)]
    linarith
  have r := Real.log_le_log (norm_pos_iff.mpr (f x z)) (w x z).le
  have e := Real.log_le_log (norm_pos_iff.mpr (f c (mem_ball_self b))) a
  have o : Real.log 5 ≤ -Real.log u := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) ((le_inv_comm₀ (by norm_num) m).mpr (by norm_num;linarith))
  by_contra! t
  have q := Real.log_lt_log (by positivity) t
  rw [Real.log_pow,Nat.cast_mul] at e
  rw [Real.log_pow,Nat.cast_add] at q
  have g : (8:ℝ) ≤ k := by exact_mod_cast v
  have j' := mul_le_mul_of_nonneg_right i (sub_nonneg.mpr r)
  have y' := mul_le_mul_of_nonpos_right g (Real.log_nonpos m.le (by linarith : u ≤ 1))
  norm_num at e q
  linarith only [e,q,o,j,j',y']

end Span

end
end MandelbrotArea.Periods.Ramified
