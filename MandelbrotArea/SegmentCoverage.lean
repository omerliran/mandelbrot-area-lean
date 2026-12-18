module

public import MandelbrotArea.SegmentGrowth
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A differential alternative on each real level

At a mean-value point the two exponential multipliers multiply to
a single factor. Thus it suffices that the dimensionless positive
growth rates remain bounded on infinitely many real segments.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Segment

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {z : ℂ} {K η : ℝ}

variable {t : ℝ}

variable (w : Row c q)
include w

public lemma mean (h : Shadow c q z) :
    ∃ t ∈ Ioo c w.record.root,
      (1-v q (q-1) t)*(w.record.root-c) = z.re-c := by
  have p := w.pos
  let f (t) := t-mark q (q-1) t
  have d (t) (l : t ∈ Icc c w.record.root) :
      HasDerivAt f (1-v q (q-1) t) t := by
    obtain ⟨_,b⟩ := (along w l).exists
    exact (hasDerivAt_id' t).sub (velocity b (by omega))
  obtain ⟨t,b,e⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ 1-v q (q-1) x)
    w.record.leg.lt (fun t l ↦ (d t l).continuousAt.continuousWithinAt)
    (fun t l ↦ d t (Ioo_subset_Icc_self l))
  refine ⟨t,b,?_⟩
  rw [eq_div_iff (sub_ne_zero.mpr w.record.leg.lt.ne')] at e
  rw [e]
  simp [f,start h p,start (at_center w.record.hit) p]

public theorem compare (h : Shadow c q z)
    (m : ∀ u ∈ Ioo c w.record.root, Cost q u K) :
    (w.record.root-c)*deriv (height q) w.record.root ≤
      Real.exp (K*(w.record.root-c))*phaseValue c (q-1) z := by
  obtain ⟨t,b,e⟩ := mean w h
  have s := slope_growth w m (Ioo_subset_Icc_self b)
  have a := square_growth w m ⟨b.1,b.2.le⟩
  have p := sub_pos.mpr w.record.leg.lt
  have v := sub_pos.mpr (h.right w)
  have d : D q (q-1) c^2*(z.re-c) = phaseValue c (q-1) z := by
    have l : ‖(c:ℂ)-z‖ = z.re-c := by
      rw [norm_sub_rev,← h.value_real w,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos v,Complex.ofReal_re]
    rw [phaseValue,l,← sq_abs (D q (q-1) c),D_abs h w.pos]
    rfl
  calc
    _ ≤ (w.record.root-c)*(Real.exp (K*(w.record.root-t))*slope q (q-1) t) :=
        mul_le_mul_of_nonneg_left s p.le
    _ = Real.exp (K*(w.record.root-t))*(D q (q-1) t^2*(z.re-c)) := by
        rw [slope,← e]; ring
    _ ≤ Real.exp (K*(w.record.root-t))*
        (Real.exp (K*(t-c))*D q (q-1) c^2*(z.re-c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a v.le) (by positivity)
    _ = _ := by
        rw [mul_assoc (Real.exp (K*(t-c))),d,← mul_assoc,← Real.exp_add,
          show K*(w.record.root-t)+K*(t-c)=K*(w.record.root-c) by ring]

/-- Dimensionless upper bounds. The tested slopes may vary across levels. -/
@[expose] public def Controlled (K : ℝ) :=
  ∃ k : ℝ, k*(w.record.root-c) ≤ K ∧ ∀ t ∈ Ioo c w.record.root, Cost q t k

public theorem covered (h : Controlled w K) : ∃ U : ↑components,
    period U = q ∧ score (c:ℂ) U ≤ (256*Real.exp K)^2 := by
  obtain ⟨k,l,b⟩ := h
  obtain ⟨x,s,_⟩ := distinguished w
  obtain ⟨U,a,_,u⟩ := w.record.hit.component c
  have t := (compare w s b).trans
    (mul_le_mul (Real.exp_le_exp.mpr l) (s.phase w) (by unfold phaseValue; positivity)
      (Real.exp_pos _).le)
  refine ⟨U,a,u.trans_le (pow_le_pow_left₀ ?_ (by linarith) _)⟩
  rw [w.record.hit.slope.deriv]
  exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr w.record.leg.lt.le)
    w.record.hit.positive.le)
omit w

public theorem coverage (b : ∃ᶠ q : ℕ in atTop, ∃ w : Row c q, Controlled w K) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  obtain ⟨q,m,l⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp b)
  have p (i) := covered (l i).choose (l i).choose_spec
  choose U y v using p
  have j : Injective U := fun i h e ↦ m.injective
    ((y i).symm.trans ((congrArg period e).trans (y h)))
  refine ⟨(l 0).choose.infinite.infinite.exceptional_mem,
    ample_of_scores U j (K := (256*Real.exp K)^2) (by positivity) ?_⟩
  exact fun i ↦ (v i).trans (le_mul_of_one_le_right (by positivity) (by simp))

public theorem failure (h : ¬ Ample (c:ℂ)) (K : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ w : Row c q, ∃ t ∈ Ioo c w.record.root,
      K < 2*(w.record.root-c)*rate q (q-1) t ∨
      (0 < 1-v q (q-1) t ∧ K*(1-v q (q-1) t) < (w.record.root-c)*transfer q (q-1) t) := by
  have u : ∀ᶠ q : ℕ in atTop, ¬ ∃ w : Row c q, Controlled w K :=
    not_frequently.mp fun b ↦ h (coverage b).2
  filter_upwards [u] with q t w
  have l := sub_pos.mpr w.record.leg.lt
  by_contra! b
  apply t
  refine ⟨w,K/(w.record.root-c),(div_mul_cancel₀ K l.ne').le,fun x hx ↦ ?_⟩
  obtain ⟨b₁,b₂⟩ := b x hx
  refine ⟨(le_div_iff₀ l).mpr (by linarith),fun p ↦ ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ l,mul_comm]
  exact b₂ p

end Segment

end
end MandelbrotArea.Rigidity
