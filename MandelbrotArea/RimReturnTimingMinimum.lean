module

public import MandelbrotArea.RimReturnTimingEnergy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# Selecting an earlier minimum of time weighted by a power of the radius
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

namespace Timing
open Surgery.VariableDisk QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {N J : ℕ} {ξ ω δ γ σ θ μ ρ : ℝ}

/-- A weighted return time, evaluated at the initial parameter. -/
@[expose] public def watch (c : ℂ) (p i : ℕ) : ℝ :=
  ((i:ℝ)+1)*‖critical i c‖^p

@[expose] public def Least (c : ℂ) (p n i : ℕ) : Prop :=
  i < n ∧ ∀ j < n, watch c p i ≤ watch c p j

public lemma least (c : ℂ) (p : ℕ) (a : 0 < n) : ∃ i, Least c p n i := by
  obtain ⟨i,y,h⟩ := Finset.exists_min_image (Finset.range n) (watch c p)
    ⟨0,Finset.mem_range.mpr a⟩
  exact ⟨i,Finset.mem_range.mp y,fun j l ↦ h j (Finset.mem_range.mpr l)⟩

public lemma Least.strict (s : c ∉ attracting) (h : Least c p n i) (u : j < i) :
    ‖critical i c‖ < ‖critical j c‖ := by
  by_contra! e
  have t := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have v : (j:ℝ) < i := by exact_mod_cast u
  apply (h.2 _ (u.trans h.1)).not_gt
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) e p)
    (by positivity : 0 ≤ (j:ℝ)+1)).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [v]) (pow_pos t p))

public lemma pace_iff (s : c ∉ attracting) (p : ℕ) :
    Pace c n B p ↔ ∀ i < n, (n:ℝ)*‖critical n c‖^p ≤ B*watch c p i := by
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have eq (i : ℕ) : B*((i:ℝ)+1)*Real.exp ((p:ℝ)*Prefix.stretch c n i) =
      B*watch c p i / ‖critical n c‖^p := by
    rw [Real.exp_nat_mul,radial s,div_pow,← mul_div_assoc,mul_assoc,watch]
  simp only [Pace,eq,le_div_iff₀ (pow_pos r p)]

public lemma Least.pace (s : c ∉ attracting) (h : Least c p n i) : Pace c i 1 p := by
  apply (pace_iff s p).mpr
  intro j v
  rw [one_mul]
  apply le_trans _ (h.2 j (v.trans h.1))
  exact mul_le_mul_of_nonneg_right (by linarith : (i:ℝ) ≤ (i:ℝ)+1) (by positivity)

public lemma Least.full (s : c ∉ attracting) (h : Least c p n i)
    (b : 0 ≤ B) (u : (n:ℝ)*‖critical n c‖^p ≤ B*watch c p i) : Pace c n B p :=
  (pace_iff s p).mpr (fun j l ↦ u.trans (mul_le_mul_of_nonneg_left (h.2 j l) b))

end Timing

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
