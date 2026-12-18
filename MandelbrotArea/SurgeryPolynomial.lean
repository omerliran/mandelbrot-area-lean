module

public import MandelbrotArea.SurgeryTuned
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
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
# A coefficient certificate for curved polynomial parameter disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Detector

open Polynomial Renorm.Visits

variable {P : ℂ[X]} {T : Tape} {b : ℕ}

public lemma polynomial_inj (h : size (P.derivative - Polynomial.C a) < ‖a‖) :
    InjOn (fun z ↦ P.eval z) (ball 0 1) := by
  let f := fun z ↦ P.eval z - a*z
  have d (z) : HasDerivAt f (P.derivative.eval z-a) z := by
    simpa only [mul_one] using! (P.hasDerivAt z).sub ((hasDerivAt_id' z).const_mul a)
  have m (z) (v : z ∈ ball (0:ℂ) 1) : ‖deriv f z‖ ≤ size (P.derivative - Polynomial.C a) := by
    rw [(d z).deriv]
    simpa only [eval_sub,eval_C] using
      eval_le (P.derivative - Polynomial.C a) (mem_ball_zero_iff.mp v).le
  intro x l y k e
  have q := (convex_ball _ _).norm_image_sub_le_of_norm_deriv_le
    (f:=f) (fun z _ ↦ (d z).differentiableAt) m k l
  change P.eval x = P.eval y at e
  have v : f x - f y = -(a*(x-y)) := by unfold f; rw [e]; ring
  rw [v,norm_neg,norm_mul] at q
  exact sub_eq_zero.mp (Classical.byContradiction fun t ↦
    (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr t)).not_ge q)

public lemma derivative_linear (c x : ℂ) (v : x ≠ 0) :
    size ((linear c x).derivative - Polynomial.C x) < ‖x‖ := by
  simpa [linear,size] using (norm_pos_iff.mpr v)

@[expose] public def check (P : ℂ[X]) (n b : ℕ) :=
  ∃ m < 10*depth n b, 4*(depth n b:ℝ)*(m+1)*2^(m+1) <
    ‖quotientRow (derivatives P.coeff n) m‖

public lemma check_iff (u : P.eval 0 ∉ attracting) :
    check P n b ↔ sensitive (fun z ↦ dyn (P.eval z) n) (depth n b) := by
  have a := P.differentiable.analyticAt 0
  have p : AnalyticAt ℂ (fun z ↦ dyn (P.eval z) n) 0 := (dyn_analytic _ _).comp a
  have q : dyn (P.eval 0) n ≠ 0 := (no_short_of_out u n).nonzero
  rw [check]
  simp only [← row,sensitive,derivatives_correct a,quotientRow_correct p q]

public lemma Tape.Correct.checked (e : T.Correct P n b) (u : P.eval 0 ∉ attracting)
    (q : check P n b) : ∃ z, ‖z‖ < 3/4 ∧ dyn (P.eval z) n = 0 := by
  refine (control u (n:=n) (b:=b) (fun _ _ ↦ P.differentiable.analyticAt _)
    ?_).sensitive ((check_iff u).mp q)
  intro z m
  rw [← tail_zero]
  exact e.region (mem_ball_zero_iff.mp m).le 0 (Nat.zero_le _)

public lemma Tape.Correct.success (e : T.Correct P n b) (u : P.eval 0 ∉ attracting)
    (q : ‖z‖ ≤ 1/32) (w : dyn (P.eval z) n = 0) : check P n b :=
  (check_iff u).mpr (signal.sensitive (entered u (e.complete u q w)))

/-- A finite certificate allowing curved polynomial parameter disks.
All inequalities depend only on the indicated finite coefficients. -/
@[expose] public def certified (c : ℂ) (n b : ℕ) :=
  ∃ (P : ℂ[X]) (a : ℂ) (T : Tape), P.eval 0 = c ∧
    size (P.derivative - Polynomial.C a) < ‖a‖ ∧ T.Correct P n b ∧ check P n b

public theorem certified.access (e : certified c n b) (u : c ∉ attracting) :
    ∃ V, Access c V n (6/7) ((2:ℝ)^b) := by
  obtain ⟨P,a,T,p,y,v,w⟩ := e
  have i := polynomial_inj y
  obtain ⟨z,t,l⟩ := v.checked (by rwa [p]) w
  obtain ⟨d,_,_,m⟩ := v.diskAt p i
  simpa only [show (3:ℝ)/4/(7/8)=6/7 by norm_num] using access_disk
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=b)) (by norm_num : (3:ℝ)/4 < 7/8)
    (by norm_num) d i p m t l

public theorem certified.price (e : certified c n b) (u : c ∉ attracting) :
    ∃ V : ↑components, period V ≤ n ∧
      dist c (central V).val * jac V ≤ 49*(2:ℝ)^b := by
  obtain ⟨V,h⟩ := e.access u
  exact ⟨V,h.1,(h.score (by positivity) (by norm_num)).trans_eq (by ring)⟩

public theorem certified_coverage (u : c ∉ attracting) (b : ℕ)
    (h : ∃ᶠ n in atTop, certified c n b) : Ample c :=
  access_coverage u (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=b)) (by norm_num : (6:ℝ)/7 < 1)
    (h.mono fun _ e ↦ e.access u)

public theorem certified_charts (u : c ∉ attracting) (b : ℕ)
    (h : ∃ᶠ n in atTop, certified c n b) :
    {V | Distortion.Chart c V (1/(196*(2:ℝ)^b)) (16*π)}.Infinite := by
  simpa only [show (4:ℝ)*(2^b/(1-6/7)^2)=196*2^b by ring] using
    access_charts u (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=b)) (by norm_num : (6:ℝ)/7 < 1)
      (h.mono fun _ e ↦ e.access u)

end Detector

end
end MandelbrotArea.Periods.Surgery
