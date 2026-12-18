module

public import MandelbrotArea.OmittedGrowth
public import MandelbrotArea.QuadraticLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Normalized squaring and its lifting property
-/

open Set Filter Function Metric
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Univalent.Punctured
noncomputable section

open Periods.Renorm
variable {f g h F : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ} {E : Set ℂ}

public lemma origin : (0:ℂ) ∈ disk := mem_ball_self one_pos

public lemma mob_ana (p : ‖x‖ < 1) : AnalyticOnNhd ℂ (mobius x) disk :=
  fun _ w ↦ (contDiffAt_mobius (n:=⊤) p (mem_ball_zero_iff.mp w)).analyticAt

public structure Pointed (f : ℂ → ℂ) : Prop where
  ana : AnalyticOnNhd ℂ f disk
  into : MapsTo f disk disk
  zero : f 0 = 0

@[expose] public def square (u : ℂ) (z : ℂ) := mobius (u^2) ((mobius u z)^2)

public lemma disk_sq (a : ‖u‖ < 1) : ‖u^2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) a (by decide)

public lemma square_map (a : ‖u‖ < 1) : Pointed (square u) := by
  have b (z : ℂ) (v : z ∈ disk) : (mobius u z)^2 ∈ disk :=
    mem_ball_zero_iff.mpr (disk_sq (norm_mobius_lt_one a (mem_ball_zero_iff.mp v)))
  exact ⟨fun z v ↦ (mob_ana (disk_sq a) _ (b z v)).comp
      (f:=fun w ↦ (mobius u w)^2) ((mob_ana a _ v).pow 2),
    fun z v ↦ mapsTo_mobius (disk_sq a) (b z v),by simp [square]⟩

public lemma square_deriv (a : ‖u‖ < 1) :
    ‖deriv (square u) 0‖ = 2 * ‖u‖ / (1 + ‖u‖^2) := by
  have d := ((mob_ana a _ origin).differentiableAt.hasDerivAt).fun_pow 2
  have b := disk_sq a
  have s := (mob_ana b ((mobius u 0)^2) (by rw [mobius_zero]; exact mem_ball_zero_iff.mpr b))
  have e := (s.differentiableAt.hasDerivAt.comp 0 d).deriv
  change deriv (square u) 0 = _ at e
  rw [e,mobius_zero,deriv_mobius_self b,deriv_mobius_zero a]
  have l {v : ℂ} (k : ‖v‖ < 1) : ‖(‖v‖^2 - 1 : ℂ)‖ = 1-‖v‖^2 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_neg (by nlinarith only [k,norm_nonneg v])]
    ring
  norm_num only [norm_mul,norm_inv,l a,l b,Complex.norm_two,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [norm_pow,show 1-(‖u‖^2)^2=(1-‖u‖^2)*(1+‖u‖^2) by ring]
  have : 0 < 1-‖u‖^2 := by nlinarith [norm_nonneg u]
  field_simp

public lemma square_lift (a : ‖u‖ < 1) (d : Pointed f) (b : ∀ z ∈ disk, f z ≠ u^2) :
    ∃ g, Pointed g ∧ ∀ z ∈ disk, square u (g z) = f z := by
  have l := disk_sq a
  have y : AnalyticOnNhd ℂ (mobius (u^2) ∘ f) disk :=
    fun z e ↦ (mob_ana l _ (d.into e)).comp (d.ana _ e)
  have k (z) (e : z ∈ disk) : (mobius (u^2) ∘ f) z ≠ 0 := by
    exact fun t ↦ b z e ((mobius_eq_zero_iff l (mem_ball_zero_iff.mp (d.into e))).mp t).symm
  obtain ⟨g,m,_,r⟩ := y.exists_root k (n:=2) (by decide)
  have q : ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h disk ∧ h 0 = u ∧
      ∀ z ∈ disk, mobius (u^2) (f z) = h z ^ 2 := by
    have e := r 0 origin
    rw [comp_apply,d.zero,mobius_zero] at e
    rcases eq_or_eq_neg_of_sq_eq_sq u (g 0) e with v|v
    · exact ⟨_,m,v.symm,r⟩
    exact ⟨-g,m.neg,v.symm,fun z s ↦ by rw [Pi.neg_apply,neg_sq]; exact r z s⟩
  obtain ⟨h,p,j,o⟩ := q
  have t (z) (s : z ∈ disk) : ‖h z‖ < 1 := by
    have e := norm_mobius_lt_one l (mem_ball_zero_iff.mp (d.into s))
    rw [o z s,norm_pow] at e
    nlinarith
  refine ⟨mobius u ∘ h,⟨fun z s ↦ (mob_ana a _ (mem_ball_zero_iff.mpr
    (t z s))).comp (p z s),fun z s ↦ mapsTo_mobius a (mem_ball_zero_iff.mpr (t z s)),
    by simp [j]⟩,?_⟩
  intro z s
  rw [square,comp_apply,mobius_mobius a (t _ s),← o _ s,
    mobius_mobius l (mem_ball_zero_iff.mp (d.into s))]

end
end MandelbrotArea.Univalent.Punctured
