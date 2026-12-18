module

public import MandelbrotArea.SurgeryShortLiftCentral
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
# An inverse past zero controls any nearby point on a root-free disk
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

@[expose] public def Free (c z : ℂ) (n : ℕ) (d : ℝ) :=
  ∀ i ≤ n, ∀ t, (quad c)^[i] t = 0 → d ≤ dist z t

public theorem free (k : 1 ≤ K) (p : 0 < d) (t : dist x z ≤ K*d)
    (w : Free c z n d)
    (h : Backward.Inverse c ((quad c)^[n] z) z n R)
    (v : 128*K*‖(quad c)^[n] z‖ < R) :
    ‖(quad c)^[n] x‖ ≤ 5*K*‖(quad c)^[n] z‖ ∧
      d*‖deriv ((quad c)^[n]) x‖ ≤ 4*‖(quad c)^[n] z‖ := by
  have u := one_pos.trans_le k
  have q := le_mul_of_one_le_left (norm_nonneg ((quad c)^[n] z)) k
  obtain ⟨y,e,b⟩ := InnerBridge.zero h (by linarith only [q,v,norm_nonneg ((quad c)^[n] z)])
  have a := (mul_le_mul_of_nonneg_right (w _ le_rfl y e)
    (norm_nonneg (deriv ((quad c)^[n]) z))).trans b
  have r : dist x z * ‖deriv ((quad c)^[n]) z‖ ≤ 2*K*‖(quad c)^[n] z‖ := by
    linarith only [mul_le_mul_of_nonneg_left a u.le,
      mul_le_mul_of_nonneg_right t (norm_nonneg (deriv ((quad c)^[n]) z))]
  obtain ⟨l,m⟩ := InnerBridge.move (x:=x) h
    (by linarith only [r,v,show 0 ≤ K*‖(quad c)^[n] z‖ by positivity])
  have o := dist_triangle ((quad c)^[n] x) ((quad c)^[n] z) 0
  rw [dist_zero_right,dist_zero_right] at o
  exact ⟨by linarith only [o,l,r,q],by linarith only [a,mul_le_mul_of_nonneg_left m p.le]⟩

@[expose] public def Control (q : ℕ) (K C : ℝ) :=
  ∀ {c z x : ℂ} {n m : ℕ} {r d : ℝ},
    c ∉ attracting → 0 < r → 0 < d → dist x z ≤ K*d → Free c z n d → n ≤ q*m →
    (∀ j < m, C*r ≤ ‖critical j c‖) → ‖(quad c)^[n] z‖ ≤ r →
    ‖(quad c)^[n] x‖ ≤ C*r ∧ d*‖deriv ((quad c)^[n]) x‖ ≤ C*r

public theorem start (k : 1 ≤ K) : Control 0 K (2*K) := by
  intro c z x n m r d _ _ _ t w h _ j
  have : n = 0 := by omega
  subst n
  have y := w 0 le_rfl 0 rfl
  rw [dist_zero_right] at y
  have v := dist_triangle x z 0
  rw [dist_zero_right,dist_zero_right] at v
  rw [iterate_zero_apply] at j
  rw [iterate_zero_apply,iterate_zero,deriv_id,norm_one,mul_one]
  constructor <;> linarith only [v,t,y,j,le_mul_of_one_le_left ((norm_nonneg _).trans j) k,
    mul_le_mul_of_nonneg_left (y.trans j) (zero_le_one.trans k),norm_nonneg z]

end ShortLift

end
end MandelbrotArea.Periods.Surgery
