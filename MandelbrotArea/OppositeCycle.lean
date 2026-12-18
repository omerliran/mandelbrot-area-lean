module

public import MandelbrotArea.FiniteBoundary
public import MandelbrotArea.ShortCover
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The first strictly preperiodic row

For this dense family the opposite of the critical value lies
on a repelling cycle. Its local continuation crosses the graph
of the moving opposite critical value transversely.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open NeutralCycle
variable {c p z v x w : ℂ} {q m i n : ℕ} {r d R k : ℝ}

public structure Base (c : ℂ) (q : ℕ) : Prop where
  pos : 0 < q
  no_center : c ∉ centers
  opposite : critical q c = -c
  repels : 1 < ‖mulAt c (-c) q‖

public lemma reflected (p : 0 < q) (c z : ℂ) :
    point c (-z) q = point c z q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [point,point,iterate_succ_apply,iterate_succ_apply,quad,neg_sq]
  rfl

public lemma opposite_value (p : 0 < q) (c : ℂ) : move q (c,-c) = critical q c :=
  (reflected p c c).trans (critical_eq q c).symm

public theorem base_of_exact (s : CenterCount.Exact 1 n c) : Base c (n+1) := by
  have p := Nat.succ_pos n
  have e := s.opposite
  rw [point,point,zero_start,show (quad c)^[1] 0 = c by simp [quad]] at e
  refine ⟨p,(fun t ↦ (s.exceptional one_pos).2.2 (centers_subset t)),e,?_⟩
  exact s.repelling one_pos (n+1) p _ ((state _ _ _).1.trans ((opposite_value p c).trans e))

public theorem dense_base (a : c ∈ frontier M) (l : 0 < r) :
    ∃ x ∈ ball c r, ∃ q, Base x q := by
  obtain ⟨n,t⟩ := (CenterCount.plentiful l).exists
  obtain ⟨x,b,h⟩ := t 1 _ a
  exact ⟨x,b,_,base_of_exact h⟩

public structure Cycle (c : ℂ) (q : ℕ) (b : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ b c
  start : b c = -c
  fixes : ∀ᶠ t in 𝓝 c, point t (b t) q = b t
  slope : deriv b c + 1 ≠ 0

namespace Base
variable (h : Base c q)
include h

public lemma fixed : point c (-c) q = -c := (opposite_value h.pos c).trans h.opposite

public lemma nonzero : c ≠ 0 := fun e ↦ h.no_center ⟨0,e⟩

public lemma transverse {b : ℂ → ℂ} (a : AnalyticAt ℂ b c) (e : b c = -c)
    (t : ∀ᶠ s in 𝓝 c, point s (b s) q = b s) : deriv b c + 1 ≠ 0 := by
  intro u
  have s : deriv b c = -1 := eq_neg_of_add_eq_zero_left u
  have b1 : HasDerivAt b (-1) c := s ▸ a.differentiableAt.hasDerivAt
  have k := (an_move q (c,-c)).differentiableAt.hasFDerivAt
  have m := k.comp_hasDerivAt_of_eq c ((hasDerivAt_id' c).prodMk b1) (Prod.ext rfl e.symm)
  have l := k.comp_hasDerivAt_of_eq c ((hasDerivAt_id' c).prodMk (hasDerivAt_id' c).neg) rfl
  have y : deriv (critical q) c = -1 := by
    have d : HasDerivAt (critical q) (fderiv ℂ (move q) (c,-c) (1,-1)) c :=
      l.congr_of_eventuallyEq (.of_forall fun w ↦ (opposite_value h.pos w).symm)
    have w : b =ᶠ[𝓝 c] move q ∘ (fun x ↦ (x,b x)) := t.mono (fun _ h ↦ h.symm)
    exact d.deriv.trans ((m.congr_of_eventuallyEq w).unique b1)
  apply Transverse.antipodal_simple
    (show critical q c + critical 0 c = 0 by rw [h.opposite]; exact neg_add_cancel _) (Nat.zero_le q)
  simp [y,critical]

public theorem cycle : ∃ b, Cycle c q b := by
  have v : dz (displacement q) (c,-c) ≠ 0 := by
    rw [dz_displacement]
    exact sub_ne_zero.mpr fun e ↦ h.repels.ne' (by rw [e,norm_one])
  obtain ⟨G,a,e,_,k⟩ := chart_parameter (an_displacement q (c,-c)) (sub_eq_zero.mpr h.fixed) v
  let b := fun s ↦ (G s).2
  have o : AnalyticAt ℂ b c := analyticAt_snd.comp a
  have f : b c = -c := congrArg Prod.snd e
  have t : ∀ᶠ s in 𝓝 c, point s (b s) q = b s := by
    filter_upwards [k] with s u
    rw [Prod.mk.injEq] at u
    have l : point (G s).1 (b s) q = b s := sub_eq_zero.mp u.1
    rwa [u.2] at l
  exact ⟨b,o,f,t,h.transverse o f t⟩

end Base

end
end MandelbrotArea.Periods.Renorm.Landing
