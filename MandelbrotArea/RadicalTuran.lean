module

public import MandelbrotArea.RadicalBarrier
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

/-!
# An integer log-concavity test for coverage along real return rows
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

/-- A test involving only the word and integer arithmetic. -/
@[expose] public def turan (v : ℕ → ℤ) : Prop :=
  (∀ n, 0 < v n) ∧ ∀ n, v n * v (n+2) ≤ v (n+1)^2

public lemma ratio_order {v : ℕ → ℤ} (e : turan v) :
    Antitone (fun n ↦ (v (n+1):ℝ) / (v n:ℝ)) := by
  have y (n : ℕ) : 0 < (v n:ℝ) := by exact_mod_cast e.1 n
  apply antitone_nat_of_succ_le
  intro n
  apply (div_le_div_iff₀ (y _) (y _)).mpr
  rw [mul_comm,← pow_two]
  exact_mod_cast e.2 n

public theorem turan_ratios (p : Hit a q) (e : turan (entries (letters a q) q)) :
    ratios a q := by
  let v := entries (letters a q) q
  have y (n : ℕ) : 0 < (v n:ℝ) := by exact_mod_cast e.1 n
  intro n
  change 4 * β a * (v n:ℝ) ≤ (v (n+1):ℝ)
  rw [← le_div_iff₀ (y n)]
  by_contra! g
  let r := (v (n+1):ℝ) / (v n:ℝ) / 4
  have h : r < β a := by unfold r; linarith
  obtain ⟨k,u,w⟩ := frequently_atTop.1 (frequently_above p h) n
  have b := (lt_div_iff₀ (y k)).2 w
  have j : (v (k+1):ℝ) / (v k:ℝ) ≤ (v (n+1):ℝ) / (v n:ℝ) := ratio_order e u
  have m : 4*r = (v (n+1):ℝ) / (v n:ℝ) := by unfold r; ring
  exact b.not_ge (j.trans_eq m.symm)

public theorem turan_estimate (w : Row c q)
    (p : turan (entries (letters w.record.root q) q)) :
    ∃ U : ↑components, period U = q ∧ score (c:ℂ) U ≤ 65536 :=
  estimate w (ratios_iff.mp (turan_ratios w.record.hit p))

public theorem turan_coverage (p : ∃ᶠ q in atTop, ∃ w : Row c q,
    turan (entries (letters w.record.root q) q)) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  refine ratio_coverage (p.mono ?_)
  rintro q ⟨w,h⟩
  exact ⟨w,turan_ratios w.record.hit h⟩

public theorem turan_obstruction (h : ¬Ample (c:ℂ)) :
    ∀ᶠ q in atTop, ∀ w : Row c q,
      ¬turan (entries (letters w.record.root q) q) := by
  have g := not_frequently.mp (fun p ↦ h (turan_coverage p).2)
  filter_upwards [g] with q e
  exact fun w h' ↦ e ⟨w,h'⟩

end Radical

end
end MandelbrotArea.Rigidity.Segment
