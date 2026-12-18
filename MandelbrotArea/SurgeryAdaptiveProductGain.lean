module

public import MandelbrotArea.SurgeryWholeProductCoverage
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
# Weighted obstruction with a prefix and the nearest earlier root
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace AdaptiveProduct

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
open PrefixPacking MovingProduct

@[expose] public def Test (c : ℂ) (n j : ℕ) (A : ℝ) :=
  ∀ k l, k+l < j → ∃ y, Earlier c n y ∧
    dist y c * ‖dyn c n‖ ≤ A*(‖critical l c‖^2*‖dyn c k‖)

public theorem multiplier (p : 0 < δ) (b : 1 ≤ B) (t : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c a : ℂ} {R : ℝ} {i j n : ℕ} {W : ℂ → ℂ},
      ReturnAt c a R δ B i j n W → Test c (i+1+j) j A →
      ‖mulAt c (W c) (j+1)‖ * ‖dyn c i‖ ≤ C * ‖dyn c (i+1+j)‖ := by
  obtain ⟨K,k,g⟩ := displacement p b
  have o := one_pos.trans_le k
  obtain ⟨C,r,h⟩ := MovingProduct.control p b (mul_pos o t)
  obtain ⟨L,v,y⟩ := MovingProduct.size p b
  refine ⟨L*C,by positivity,?_⟩
  intro c a R i j n W u f
  have H : MovingProduct.Budget c i j (dist (follow W c) (critical (i+1) c)) (K*A) := by
    intro k' l e
    obtain ⟨x,m,d⟩ := f _ _ e
    have j₀ := g u _ m
    have U := MovingProduct.weight_pos u.outside i j
    rw [← MovingProduct.weight_eq] at d
    linarith only [mul_le_mul_of_nonneg_right j₀ U.le,mul_le_mul_of_nonneg_left d o.le]
  have J := MovingProduct.weight_pos u.outside i j
  apply (mul_le_mul_of_nonneg_right (h u H) (norm_nonneg _)).trans
  rw [← MovingProduct.weight_eq,critical_step]
  linarith only [mul_le_mul_of_nonneg_right (y u).1
    (by positivity : 0 ≤ C*MovingProduct.weight c i j*‖dyn c i‖)]

public theorem obstruction (s : c ∉ attracting) (u : ¬Ample c)
    (p : 0 < δ) (b : 1 ≤ B) (t : 0 < A) :
    ∀ᶠ m in atTop, δ ≤ Contacts.gain c m → ∀ i j, i+1+j = m →
      PrefixPacking.Protected c i j B → ‖dyn c m‖ ≤ A*‖dyn c i‖ →
      ∃ k l, k+l < j ∧ ∀ y, Earlier c m y →
        A * (‖critical l c‖^2*‖dyn c k‖) < dist y c * ‖dyn c m‖ := by
  obtain ⟨C,k,h⟩ := multiplier p b t
  obtain ⟨N,F⟩ := eventually_atTop.mp (Span.free_unbounded s u p b (mul_pos k t))
  filter_upwards [eventually_ge_atTop (2*N+1)] with m l
  rintro v i j rfl y Z
  obtain ⟨a,R,W,z⟩ := PrefixPacking.reach s p v y
  have H := F (max i j) (by omega) z.pos z.prior z.room z.initial z.final z.scale z.branch z.contact
  have t' : ¬ Test c (i+1+j) j A := by
    intro f
    linarith only [mul_lt_mul_of_pos_right H (norm_pos_iff.mpr (no_short_of_out s i).nonzero),
      h z f,mul_le_mul_of_nonneg_left Z k.le]
  unfold Test at t'
  push Not at t'
  exact t'

public theorem coverage (s : c ∉ attracting)
    (p : 0 < δ) (b : 1 ≤ B) (t : 0 < A)
    (h : ∃ᶠ m in atTop, δ ≤ Contacts.gain c m ∧ ∃ i j, i+1+j = m ∧
      PrefixPacking.Protected c i j B ∧ ‖dyn c m‖ ≤ A*‖dyn c i‖ ∧ Test c m j A) :
    Ample c := by
  by_contra f
  obtain ⟨m,⟨v,i,j,e,g,k,d⟩,z⟩ := (h.and_eventually (obstruction s f p b t)).exists
  obtain ⟨a,r,l,w⟩ := z v i j e g k
  obtain ⟨y,u,H⟩ := d _ _ l
  exact (w _ u).not_ge H

end AdaptiveProduct

end
end MandelbrotArea.Periods.Surgery
