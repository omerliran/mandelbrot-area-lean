module

public import MandelbrotArea.SurgeryLayerShift
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Simultaneous exterior comparison on a common disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Layer

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d : ℝ}


public lemma bound (u : Geometry c n R 4 B) (s : c ∉ attracting)
    (a : 1 ≤ C) (m : Low c C n) (j : i ≤ n) (l : Real.log (((n:ℝ)+1)^3*C) ≤ 4*B)
    (k : A*R = B*d) (v : d ≤ R) (h : dist c y = d) :
    ‖Circuit.outer c n i (8*R) y‖ ≤ C * Real.exp (528*A) := by
  have e : 0 ≤ d := by rw [← h]; exact dist_nonneg
  have f := shift (x:=c) u s a (le_refl n) l k v
    (by rw [dist_self]; exact e) h (by rw [outside_base s]; exact m.bounded)
  rw [outside_base s,outside_ratio j,norm_mul] at f
  have r := f.trans (mul_le_mul_of_nonneg_left (cancel u s a m j l k v h) (Real.exp_pos _).le)
  have p := u.positive
  have b : y ∈ ball c (4*R) := by
    rw [mem_ball,dist_comm,h]
    linarith only [v,p]
  have w := u.minimum s j (outside_analytic c n i (2*(4*R))) (split s j _) b
  rw [show (8:ℝ)*R = 2*(4*R) by ring]
  apply le_of_mul_le_mul_right _ (pos_of_mul_pos_right (one_pos.trans_le w)
    (by unfold fee; positivity))
  rw [show 528*A = 264*A+264*A by ring,Real.exp_add]
  exact r.trans_eq (by ring)

@[expose] public def loss (c : ℂ) (C : ℝ) (n : ℕ) (R d : ℝ) :=
  (528 * (10^14 * cost c C n R)) * (d/R)

public lemma outer (s : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n)
    (j : i ≤ n) (t : period H ≤ n) (v : dist c (central H).val ≤ R) :
    ‖Circuit.outer c n i (8*R) (central H)‖ ≤
      C * Real.exp (loss c C n R (dist c (central H).val)) := by
  have p := (center_dist_pos s _).trans_le v
  have u := geometry (C:=C) s p t v le_rfl
  have l := cost_log c C n R
  have b := cost_one c C n R
  rw [loss,mul_assoc]
  exact bound u s a m j (by linarith only [b,l])
    (by rw [mul_assoc,div_mul_cancel₀ _ p.ne']) v rfl

end Layer

end
end MandelbrotArea.Periods.Surgery
