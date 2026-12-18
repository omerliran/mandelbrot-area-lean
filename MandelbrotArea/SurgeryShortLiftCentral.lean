module

public import MandelbrotArea.SurgeryShortLiftGrowth
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Short critical avoidance supplies the lift estimates at zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShortLift

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct

public lemma central (s : c ∉ attracting) (p : 0 < L) (w : n ≤ q*m) (t : 0 < q)
    (e : K = 65536*(q:ℝ)^3)
    (g : ∀ r < m, 32*K*L ≤ ‖critical r c‖) (h : ‖y‖ ≤ L) :
    Rule c y n m (1/(K*L)) L := by
  have k : 1 ≤ K := by
    have z : 1 ≤ (q:ℝ) := by exact_mod_cast t
    rw [e]
    linarith only [one_le_pow₀ z (n:=3)]
  have v := one_pos.trans_le k
  have o (i : ℕ) (l : i < m) : 32*L ≤ ‖critical i c‖ := by
    linarith only [g i l,le_mul_of_one_le_left p.le k]
  have d (i : ℕ) (u : dist (critical i c) y < L) : ‖critical i c‖ ≤ 2*L := by
    have j := dist_triangle (critical i c) y 0
    rw [dist_zero_right,dist_zero_right] at j
    linarith only [h,j,u]
  constructor
  · intro i l
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith only [mul_le_mul (o i l) (g i l) (show 0 ≤ 32*K*L by positivity)
      (norm_nonneg (critical i c)),show 0 < K*L^2 by positivity]
  · intro i l f
    rw [e]
    exact floor s p l w t o (d i f)
  · intro i j l _ u f b
    exact rise s p l u (fun r e ↦ by linarith only [o r e,p]) (d i f) (d j b)

public lemma Stop.time (p : 0 < L)
    (g : ∀ k < m, 4*L ≤ ‖critical k c‖) (u : ε ≤ 1/8)
    (a : ‖y‖ ≤ L) (x : dist (critical i c) y ≤ ε*R)
    (z : 0 < R) (e : R ≤ L) : m ≤ i := by
  by_contra! t
  have h := dist_triangle (critical i c) y 0
  rw [dist_zero_right,dist_zero_right] at h
  linarith only [x,g i t,p,z,e,a,h,mul_le_mul_of_nonneg_right u z.le]

end ShortLift

end
end MandelbrotArea.Periods.Surgery
