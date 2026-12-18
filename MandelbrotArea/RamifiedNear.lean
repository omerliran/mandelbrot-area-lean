module

public import MandelbrotArea.RamifiedLocal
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
# Patching the short lift onto a branch that first stops at the boundary of the disk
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

public lemma Stops.branch (h : Stops c z n H) (p : 0 < R) (v : R ≤ 1)
    (x : n < 2*period H) (e : Free H n R) (high : gapCost 4096 < R * jac H)
    (y : 64*‖d‖ ≤ Marked.windowRadius R) (a : d ≠ 0)
    (g₀ : Pull c (dist c (central H).val - ‖d‖/8) n g) (g₁ : g c = z)
    (g₂ : (central H).val+d ∈ ball c (dist c (central H).val - ‖d‖/8)) :
    ∃ F q b, q+1+b = n ∧ period H = q+1 ∧ Single (central H) (64*‖d‖) q b F ∧
      F ((central H).val+d) = (quad ((central H).val+d))^[b+1] (g ((central H).val+d)) := by
  obtain ⟨r,j,q,f,l,j₀,t,k,o,m,w⟩ := h.data
  let b := j-1
  have j' : j = b+1 := by unfold b;omega
  have n' : n = q+1+b := by omega
  obtain ⟨F,m₀,m₁⟩ := (show Free H (q+1+b) R by rwa [← n']).local_branch
    p v high k (by omega) y
  have i : dist c (central H).val < r := h.dist_eq.trans_lt l
  have u := norm_pos_iff.mpr a
  have k' : dist c (central H).val - ‖d‖/8 ≤ r := by linarith only [i,u]
  have z₀ : (central H).val+d ∈ ball (central H).val R := by
    apply Marked.window_sub p
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    linarith only [y,u]
  have b' := agree o m₀ (w.trans m₁.base.symm) (mem_ball.mpr (by rwa [dist_comm]))
    (ball_subset_ball k' g₂) z₀
  have a' := match_at o (show Pull c (dist c (central H).val - ‖d‖/8) (q+1+b) g by
    rwa [← n']) k' (by rwa [g₁,← j']) g₂
  exact ⟨F,q,b,n'.symm,k,m₁,b'.symm.trans a'⟩

public lemma small_scale (p : 0 < ε) :
    ∃ L, 1 ≤ L ∧ ∀ a c d : ℂ, Segment c a d L →
      64*‖d‖ ≤ Marked.windowRadius (ε * dist c a) := by
  have q := Marked.window_pos (R := 1) one_pos
  let L := max 1 (64/(Marked.windowRadius 1 * ε))
  have r : 64 ≤ Marked.windowRadius 1 * ε * L :=
    (div_le_iff₀' (by positivity)).mp (le_max_right _ _)
  refine ⟨L,le_max_left _ _,fun a c d m ↦ ?_⟩
  rw [window_factor,m.length]
  linarith only [mul_le_mul_of_nonneg_right r (norm_nonneg d)]

public lemma Stops.small (h : Stops c z n H) (s : InfiniteReturns c)
    (e : (quad c)^[n] z = 0) : dist c (central H).val ≤ 2 := by
  rw [h.dist_eq]
  have p := (period_pos H).trans_le h.le
  apply le_trans (b := ‖c‖) _ (critical_bound s.exceptional_mem.1 0)
  exact csSup_le ⟨_,regular_inside s.exceptional_mem.2 p e⟩ fun _ y ↦ regular_le p y

end
end MandelbrotArea.Periods.Ramified
