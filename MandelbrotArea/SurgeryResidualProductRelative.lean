module

public import MandelbrotArea.SurgeryResidualProductGain
public import MandelbrotArea.RimReturnGapTubeQuiet
public import MandelbrotArea.LocalCubicReturn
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
# Pinning before squaring at any prescribed relative accuracy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ResidualProduct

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

public lemma witness_ratio (s : c ∉ attracting) (h : Witness c n i j A C) :
    A*‖dyn c i‖ < Span.scaleCost*‖dyn c n‖ := by
  obtain ⟨y,⟨l,p,g⟩,q⟩ := Span.first_root s j
  have t := h.1
  have w := h.2.2 y ⟨l,by omega,g⟩
  apply lt_of_mul_lt_mul_left _ (sq_nonneg ‖critical j c‖)
  linarith only [w,mul_le_mul_of_nonneg_right q (norm_nonneg (dyn c n))]

public theorem relative (s : c ∈ exceptional) (u : ¬Ample c) (p : 0 < δ)
    (a : 1 ≤ C) (e : 0 < ε) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → δ ≤ Contacts.gain c n →
      ∀ {i j : ℕ} {A : ℝ}, Witness c n i j A C →
        dist (critical i c) (critical n c) < ε*‖critical n c‖ := by
  have q := one_pos.trans_le a
  let H := max 1 (C*B/ε)
  have l : 1 ≤ H := le_max_left _ _
  have k := one_pos.trans_le l
  have t := (div_le_iff₀ e).mp (show C*B/ε ≤ H from le_max_right _ _)
  filter_upwards [Gap.PhaseTube.quiet s u l p] with n H₀
  intro V g i j A w
  have f : ¬ Gap.Shielded c n H := fun E ↦ g.not_gt (H₀ E)
  unfold Gap.Shielded at f
  push Not at f
  obtain ⟨z,m,y,d,r⟩ := f
  have Z := w.2.1 y ⟨z,m,d⟩
  have W := norm_pos_iff.mpr (LocalSize.no_zero s.2 n)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ‖critical n c‖ by positivity)
  rw [critical_step] at V
  linarith only [mul_le_mul_of_nonneg_left Z W.le,
    mul_le_mul_of_nonneg_left V (mul_nonneg q.le (dist_nonneg (x:=y) (y:=c))),
    mul_le_mul_of_nonneg_right t (dist_nonneg (x:=y) (y:=c)),
    mul_lt_mul_of_pos_left r e,mul_pos e (sq_pos_of_pos W)]

public lemma early (s : c ∉ attracting) (h : Witness c n i j A C)
    (r : dist (critical i c) (critical n c) ≤ ‖critical n c‖)
    (m : ℕ) (t : 0 < m) (b : ‖dyn c (n+1)‖ ≤ B)
    (e : 8192*(m:ℝ)^3*Span.scaleCost*B ≤ A) :
    ∃ k, m*(k+1) < i+1 ∧ ‖critical k c‖ < 32*‖critical n c‖ := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have q := norm_pos_iff.mpr (no_short_of_out s i).nonzero
  have o : 0 < (m:ℝ) := by exact_mod_cast t
  have z := one_pos.trans_le Span.scale_one
  have v : ‖critical i c‖ ≤ 2*‖critical n c‖ := by
    have g := dist_triangle (critical i c) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at g
    linarith only [r,g]
  have X : 4096*(m:ℝ)^3*‖dyn c (i+1)‖ < 1 := by
    rw [critical_step]
    rw [critical_step] at b
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ Span.scaleCost*‖critical n c‖*‖dyn c n‖ by positivity)
    linarith only [mul_lt_mul_of_pos_right (witness_ratio s h) p,
      mul_le_mul_of_nonneg_right e (mul_pos q p).le,
      mul_le_mul_of_nonneg_right b (show 0 ≤ 8192*(m:ℝ)^3*Span.scaleCost*‖dyn c i‖*‖critical n c‖ by positivity),
      mul_le_mul_of_nonneg_right v (show 0 ≤ 8192*(m:ℝ)^3*Span.scaleCost*‖dyn c i‖*‖critical n c‖*‖dyn c n‖ by positivity)]
  obtain ⟨k,l,g⟩ := LocalCubic.fraction (no_short_of_out s _) t X
  exact ⟨k,l,by linarith only [g,v]⟩

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
