module

public import MandelbrotArea.RamifiedEarly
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
# The largest disk of regular continuation of an inverse orbit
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

@[expose] public def Regular (c z : ℂ) (n : ℕ) (R : ℝ) := ∃ f, Pull c R n f ∧ f c = z

@[expose] public def reach (c z : ℂ) (n : ℕ) := sSup {R | Regular c z n R}

public lemma zero_root (e : (quad 0)^[n] z = 0) : z = 0 := by
  induction n generalizing z with
  | zero => exact e
  | succ n ih =>
    rw [iterate_succ_apply] at e
    simpa [quad] using ih e

public lemma regular_le (p : 0 < n) (r : Regular c z n R) : R ≤ ‖c‖ := by
  by_contra! v
  obtain ⟨f,h,_⟩ := r
  have e : (0:ℂ) ∈ ball c R := mem_ball.mpr (by rwa [dist_zero_left])
  exact h.simple_root p e (zero_root (h.ends _ e))

public lemma bounded (c z : ℂ) (p : 0 < n) : BddAbove {R | Regular c z n R} :=
  ⟨‖c‖,fun _ i ↦ regular_le p i⟩

public lemma nearby_clear (s : InfiniteReturns c) (n : ℕ) :
    ∃ R : ℝ, 0 < R ∧ clear c R n := by
  have e : ∀ᶠ t in 𝓝 c, ∀ i ∈ Finset.range n, critical i t ≠ 0 :=
    (Finset.eventually_all _).mpr fun i _ ↦
      (critical_entire i).continuous.continuousAt.eventually_ne (s.no_center i)
  obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp e
  exact ⟨r,p,fun _ b _ l ↦ h b _ (Finset.mem_range.mpr l)⟩

public lemma positive (s : InfiniteReturns c) (p : 0 < n) (e : (quad c)^[n] z = 0) :
    0 < reach c z n := by
  obtain ⟨r,b,h⟩ := nearby_clear s n
  exact b.trans_le (le_csSup (bounded c z p) (show Regular c z n r from moving h le_rfl e b))

public lemma regular_of_lt (s : InfiniteReturns c) (p : 0 < n) (e : (quad c)^[n] z = 0)
    (v : R < reach c z n) : Regular c z n R := by
  obtain ⟨r,b,h⟩ := nearby_clear s n
  obtain ⟨_,⟨f,w,x⟩,k⟩ :=
    (lt_csSup_iff (bounded c z p) ⟨r,moving h le_rfl e b⟩).mp v
  exact ⟨f,Route.restrict w (ball_subset_ball k.le),x⟩

public lemma fails (p : 0 < n) (v : reach c z n < R) : ¬Regular c z n R :=
  fun h ↦ v.not_ge (le_csSup (bounded c z p) h)

public theorem crowded_disk (s : InfiniteReturns c) (k : ¬Ample c) (α : 0 < A) (β : 1 ≤ B) :
    ∀ᶠ n in atTop, ∀ z, Slow c z n A B → Compete c n (66*reach c z n) := by
  filter_upwards [crowded s.exceptional_mem.2 k α β,eventually_gt_atTop 0] with n h l z y
  have p := positive s l y.1
  have b := h z y ((66/65)*reach c z n) (by positivity) (fails l (by linarith only [p]))
  rwa [show 65 * (66/65*reach c z n) = 66*reach c z n by ring] at b

end
end MandelbrotArea.Periods.Ramified
