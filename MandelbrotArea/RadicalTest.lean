module

public import MandelbrotArea.RadicalInteger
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
# Exact coefficient comparison at the center
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

@[expose] public def ratios (a : ℝ) (q : ℕ) :=
  ∀ n, 4*β a*(entries (letters a q) q n:ℝ) ≤ (entries (letters a q) q (n+1):ℝ)

public lemma adjusted_sub (a : ℝ) (q : ℕ) :
    adjusted a q = fun s ↦ invProd (word a q) q s - β a*(s*invProd (word a q) q s) := by
  ext s
  simp only [adjusted,div_eq_mul_inv,coord,inv_inv,invProd]
  ring

public lemma adjusted_next (a : ℝ) (q n : ℕ) :
    jet (adjusted a q) (n+1) = (entries (letters a q) q (n+1):ℝ) -
      4*β a*(entries (letters a q) q n:ℝ) := by
  have h := inv_start (word a q) q
  have g : AnalyticAt ℝ (fun s ↦ s*invProd (word a q) q s) 0 := analyticAt_id.mul h
  have f : AnalyticAt ℝ (fun s ↦ β a*(s*invProd (word a q) q s)) 0 := analyticAt_const.mul g
  rw [adjusted_sub,jet_sub h f,jet_scale g,jet_next h,orbit_jet,orbit_jet]
  ring

public theorem ratios_iff : ratios a q ↔ positiveJet (adjusted a q) 0 := by
  rw [positive_iff]
  constructor
  · intro h n
    cases n with
    | zero => simp [jet_zero,adjusted,product_zero]
    | succ n => rw [adjusted_next]; exact sub_nonneg.mpr (h n)
  · intro h n
    exact sub_nonneg.mp ((adjusted_next a q n) ▸ h (n+1))

public theorem ratio_coverage (p : ∃ᶠ q in atTop, ∃ w : Row c q, ratios w.record.root q) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  refine coverage (p.mono ?_)
  rintro q ⟨w,h⟩
  exact ⟨w,ratios_iff.mp h⟩

end Radical

end
end MandelbrotArea.Rigidity.Segment
