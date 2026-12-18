module

public import MandelbrotArea.RouteObstruction
public import MandelbrotArea.RealCorridor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Continuation of the specific real precritical branch suffices
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

open Renorm.Visits.Punctures.Contacts

variable {δ : ℝ}

@[expose] public def Extension (w : Row c q) (δ : ℝ) :=
  ∀ t ∈ Icc c w.record.root, ∃ g, Schottky.Pull t (δ*(w.record.root-c)) (q-1) g ∧
    g t = (mark q (q-1) t:ℂ)

public theorem extension_tube (w : Row c q) (b : Extension w δ) :
    Route.Tube c (q-1) δ 128 := by
  let T := w.record.root-c
  let γ (s : ℝ) : ℂ := ((c+s:ℝ):ℂ)
  let Z (s : ℝ) : ℂ := mark q (q-1) (c+s)
  have y := w.record.leg.lt
  have p : 0 < T := sub_pos.mpr y
  have v (s) (u : s ∈ Icc 0 T) : c+s ∈ Icc c w.record.root := by
    change s ∈ Icc 0 (w.record.root-c) at u
    constructor <;> linarith only [u.1,u.2]
  have a : ContinuousOn (fun s : ℝ ↦ c+s) (Icc 0 T) :=
    continuousOn_const.add continuousOn_id
  have l : q-1 < q := by have := w.pos; omega
  refine ⟨T,γ,Z,p,by simp [γ],?_,?_,?_,?_,?_,?_,?_⟩
  · exact Complex.continuous_ofReal.comp_continuousOn a
  · intro x _ y _ k
    rw [dist_eq_norm,show γ y - γ x = ((y-x:ℝ):ℂ) by simp [γ],
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr k)]
  · exact Complex.continuous_ofReal.comp_continuousOn ((continuous_mark w l).comp a v)
  · intro s m
    exact b _ (v s m)
  · intro s m
    exact (mark_shadow w (v s m)).ends
  · simp [Z,γ,T,start (at_center w.record.hit) w.pos]
  simp only [Z,add_zero]
  exact (mark_shadow w (left_mem_Icc.mpr y.le)).phase w

public theorem extension_estimate (p : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ {c : ℝ} {q : ℕ} (w : Row c q), Extension w δ →
      ∃ H : ↑components, period H = q ∧ score c H ≤ T := by
  obtain ⟨T,s,u⟩ := Route.tube_estimate p (show (0:ℝ) < 128 by norm_num)
  refine ⟨T,s,fun w h ↦ ?_⟩
  simpa only [Nat.sub_add_cancel w.pos] using
    u w.infinite.infinite.exceptional_mem.2 (extension_tube w h)

public theorem extension_coverage (p : 0 < δ)
    (v : ∃ᶠ q in atTop, ∃ w : Row c q, Extension w δ) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  obtain ⟨T,s,t⟩ := extension_estimate p
  obtain ⟨_,w,_⟩ := v.exists
  refine ⟨w.infinite.infinite.exceptional_mem,Visits.infinite_scores s ?_⟩
  intro k
  have m := (k.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨q,⟨w,f⟩,y⟩ := (v.and_eventually m).exists
  obtain ⟨H,j,e⟩ := t w f
  exact (y H e).ne j

public theorem extension_obstruction (s : ¬Ample (c:ℂ)) (p : 0 < δ) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∃ t ∈ Icc c w.record.root,
      Route.Collision t (mark q (q-1) t) (q-1) (δ*(w.record.root-c)) := by
  by_contra! v
  exact s (extension_coverage p (v.mono fun _ ⟨w,u⟩ ↦
    ⟨w,fun t l ↦ (Route.continues_iff (mul_pos p (sub_pos.mpr w.record.leg.lt))
      (mark_shadow w l).ends).mpr (u t l)⟩)).2

end
end MandelbrotArea.Rigidity.Segment
