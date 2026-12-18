module

public import MandelbrotArea.SurgeryBlocksPrice
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Comparison at the last earlier return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Blocks

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open SingleDeep
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public structure Meet (c z : ℂ) (n i : ℕ) (R : ℝ) (g : ℂ → ℂ) : Prop where
  depth : i ≤ n
  sheet : Pullback c ((quad c)^[n] z) i R g
  base : g 0 = (quad c)^[n-i] z
  hit : c ∈ g '' disk

namespace Meet
variable (h₀ : Meet c z n i R g)
include h₀

public lemma target : dist (critical i c) ((quad c)^[n] z) < R := by
  obtain ⟨v,l,b⟩ := h₀.hit
  have q := h₀.sheet.solves v l
  rw [b,← critical_eq] at q
  rw [q,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg h₀.sheet.pos.le]
  exact mul_lt_of_lt_one_right h₀.sheet.pos (mem_ball_zero_iff.mp l)

public lemma compare (a : Last c i ℓ k r)
    (b : Backward.Inverse c (critical i c) (critical ℓ c) k R) :
    dist ((quad c)^[n-k] z) (critical ℓ c) * ‖mulAt c (critical ℓ c) k‖ ≤ 514*R := by
  have d := h₀.depth
  have l := a.time
  have v := Backward.through h₀.sheet (show k ≤ i by omega)
  rw [show i-k=ℓ by omega] at v
  obtain ⟨v',m,e⟩ := h₀.hit
  obtain ⟨w,W,o⟩ := b
  have q := Cascade.midpoint v W m (by rw [comp_apply,e,o,← critical_eq])
  rwa [comp_apply,h₀.base,← iterate_add_apply,show ℓ+(n-i)=n-k by omega,o] at q

public lemma far (a : Last c i ℓ k r) (p : 0 < r)
    (b : Backward.Inverse c (critical i c) (critical ℓ c) k R)
    (v : r^2 ≤ dist ((quad c)^[n-k] z) c) :
    r^2 * ‖mulAt c (critical ℓ c) k‖ ≤ 1028*R := by
  have d : r^2 ≤ 2*dist ((quad c)^[n-k] z) (critical ℓ c) := by
    linarith only [a.close,v,dist_triangle ((quad c)^[n-k] z) (critical ℓ c) c,sq_pos_of_pos p]
  linarith only [h₀.compare a b,mul_le_mul_of_nonneg_right d (norm_nonneg (mulAt c (critical ℓ c) k))]

end Meet

end Blocks

end
end MandelbrotArea.Periods.Surgery
