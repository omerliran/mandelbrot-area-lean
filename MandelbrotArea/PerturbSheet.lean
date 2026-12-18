module

public import MandelbrotArea.PerturbLiftDisk
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Lifting an arbitrary attracting solution and comparing its phases
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

public lemma mul_limit (h : 0 < k) : Tendsto (fun n : ℕ ↦ k*n) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n h) tendsto_id

public lemma Inside.same (h : Inside F k a x) (j : Inside F n a y) :
    n = k ∧ (∃ i : ℕ, y = (act F a)^[i] x) ∧ mult F n a y = mult F k a x := by
  obtain ⟨m,t⟩ := h.synchronize
  obtain ⟨r,l⟩ := j.capture.2
  have v := l.comp (mul_limit h.pos)
  have b := ((h.shift m).slice r).continuousAt.tendsto.comp (t.comp (mul_limit j.pos))
  have e : y = (act F a)^[r+m] x := by
    rw [iterate_add_apply]
    apply tendsto_nhds_unique v (b.congr' ?_)
    refine Eventually.of_forall fun i ↦ ?_
    simp only [comp_def]
    rw [← shifts,add_comm r,mul_left_comm k n]
  have p : n = k := by rw [← j.exact,e];exact (h.rotate (r+m)).exact
  refine ⟨p,⟨_,e⟩,?_⟩
  rw [e,p,h.weight]

public structure Sheet (T : ℂ → ℂ × ℂ → ℂ) (k : ℕ) where
  g : ℂ → ℂ → ℂ
  mark : ℂ → ℂ → ℂ
  analytic : AnalyticOnNhd ℂ (uncurry g) bidisk
  periodic : AnalyticOnNhd ℂ (uncurry mark) bidisk
  inside : ∀ {e w : ℂ}, ‖e‖ < 1 → ‖w‖ < 1 → Inside (T e) k (g e w) (mark e w)
  weight : ∀ {e w : ℂ}, ‖e‖ < 1 → ‖w‖ < 1 → mult (T e) k (g e w) (mark e w) = w

public theorem Deformation.sheet (d : Deformation T) (u : ‖e‖ < 1)
    (h : Inside (T e) k a x) :
    ∃ b : Sheet T k, b.g e (mult (T e) k a x) = a ∧
      b.mark e (mult (T e) k a x) = x := by
  have p : (e,a,x) ∈ exactSet T k := ⟨u,h⟩
  have v : (e,mult (T e) k a x) ∈ bidisk := in_bidisk.mpr ⟨u,h.attracting⟩
  have j : system T k (e,a,x) = line (e,mult (T e) k a x) :=
    Prod.ext rfl (Prod.ext (sub_eq_zero.mpr h.fixed) rfl)
  obtain ⟨f,q,b,t⟩ := d.analytic_lift p v j
  let g := fun e w ↦ (f (e,w)).2.1
  let m := fun e w ↦ (f (e,w)).2.2
  have r (z) (hz : z ∈ bidisk) : (f z).1 = z.1 := congrArg Prod.fst (t z hz).2
  refine ⟨⟨g,m,fun z hz ↦ analyticAt_fst.comp (analyticAt_snd.comp (q z hz)),
    fun z hz ↦ analyticAt_snd.comp (analyticAt_snd.comp (q z hz)),?_,?_⟩,
    congrArg (fun y ↦ y.2.1) b,congrArg (fun y ↦ y.2.2) b⟩
  · intro s w hs hw
    have l : (s,w) ∈ bidisk := in_bidisk.mpr ⟨hs,hw⟩
    have y : Inside (T (f (s,w)).1) k (g s w) (m s w) := (t _ l).1.2
    rwa [r _ l] at y
  · intro s w hs hw
    have l : (s,w) ∈ bidisk := in_bidisk.mpr ⟨hs,hw⟩
    have y : mult (T (f (s,w)).1) k (g s w) (m s w) = w :=
      congrArg (fun z ↦ z.2.2) (t _ l).2
    rwa [r _ l] at y

end
end MandelbrotArea.Periods.Perturbation
