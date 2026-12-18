module

public import MandelbrotArea.SurgerySplit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Derivative records in every renormalization tower
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tower

open Envelope

variable {q : ℕ} {W : Set ℂ}

public lemma Gate.charge (buf : Gate c q U δ) (b : 1 ≤ B) : 1 ≤ B/δ^q := by
  rw [le_div_iff₀ (pow_pos buf.pos _),one_mul]
  exact (pow_le_one₀ buf.pos.le buf.small).trans b

public lemma Gate.rounded (buf : Gate c q U δ) (a : Level c q U W)
    (h : tracks c x n δ) (t : x ∈ tailRegion n B) :
    Frame c q U δ x (n/q) (B/δ^q) :=
  Frame.of_tracks a h (blocks_le q n) (buf.toBuffer.round h t)

public theorem Gate.frequent (buf : Gate c q U δ) (a : Level c q U W)
    (h : ∃ᶠ n : ℕ in atTop, c ∈ tailRegion n B) :
    ∃ᶠ m : ℕ in atTop, Frame c q U δ c m (B/δ^q) := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,l,t⟩ := frequently_atTop.mp h (N*q)
  exact ⟨n/q,(Nat.le_div_iff_mul_le a.pos).mpr l,
    buf.rounded a (tracks.refl c n buf.pos) t⟩

public theorem frequent (u : InfiniteReturns c) (a : Level c q U W) :
    ∃ δ B, Gate c q U δ ∧ 1 ≤ B ∧ ∃ᶠ m : ℕ in atTop, Frame c q U δ c m B := by
  obtain ⟨δ,buf⟩ := gate u a
  obtain ⟨B,b,h⟩ := frequent_tailRegion
  exact ⟨δ,_,buf,buf.charge b,buf.frequent a (h c u)⟩

public lemma center_zero (l : period V ≤ n) : dyn (central V).val n = 0 := by
  by_contra e
  have p := period_pos V
  exact orbit_nonzero e (by omega : period V - 1 < n) (Visits.central_hit V).hit

public lemma Gate.rounded_zero (buf : Gate c q U δ) (t : tracks c x n δ) (h : dyn x n = 0) :
    ∃ V : ↑components, (central V).val = x ∧ q ∣ period V ∧ period V ≤ (n/q)*q := by
  obtain ⟨V,rfl,p⟩ := center_of_vanishing h
  have d := buf.toBuffer.center_divides t (p.trans (Nat.le_succ n))
  refine ⟨V,rfl,d,?_⟩
  obtain ⟨k,z⟩ := d
  rw [mul_comm] at z
  rw [z] at p ⊢
  exact Nat.mul_le_mul_right q ((Nat.le_div_iff_mul_le buf.period_pos').mpr p)

end Tower

end
end MandelbrotArea.Periods.Surgery
