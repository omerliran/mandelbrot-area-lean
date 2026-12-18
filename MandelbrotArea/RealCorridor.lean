module

public import MandelbrotArea.PathCoverage
public import MandelbrotArea.MarkOrder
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
# A real interval needs clearance only in a thin neighborhood
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

open Renorm.Visits.Punctures.Contacts

variable {δ : ℝ}

@[expose] public def Corridor (w : Row c q) (δ : ℝ) :=
  ∀ t ∈ Icc c w.record.root, Schottky.clear (t:ℂ) (δ*(w.record.root-c)) (q-1)

public lemma mark_shadow (w : Row c q) (p : t ∈ Icc c w.record.root) :
    Shadow t q (mark q (q-1) t) := by
  obtain ⟨z,h⟩ := (along w p).exists
  rw [start h w.pos,show (z.re:ℂ) = z from h.coe one_pos w.pos]
  exact h

public theorem corridor_path (w : Row c q) (b : Corridor w δ) :
    Route.Path c (q-1) δ 128 := by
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

public theorem corridor_estimate (p : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ {c : ℝ} {q : ℕ} (w : Row c q), Corridor w δ →
      ∃ H : ↑components, period H = q ∧ score c H ≤ T := by
  obtain ⟨T,s,u⟩ := Route.path_estimate p (show (0:ℝ) < 128 by norm_num)
  refine ⟨T,s,fun w h ↦ ?_⟩
  simpa only [Nat.sub_add_cancel w.pos] using
    u w.infinite.infinite.exceptional_mem.2 (corridor_path w h)

public theorem corridor_coverage (p : 0 < δ)
    (v : ∃ᶠ q in atTop, ∃ w : Row c q, Corridor w δ) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  obtain ⟨T,s,t⟩ := corridor_estimate p
  obtain ⟨_,w,_⟩ := v.exists
  refine ⟨w.infinite.infinite.exceptional_mem,Visits.infinite_scores s ?_⟩
  intro k
  have m := (k.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨q,⟨w,f⟩,y⟩ := (v.and_eventually m).exists
  obtain ⟨H,j,e⟩ := t w f
  exact (y H e).ne j

public theorem corridor_obstruction (s : ¬Ample (c:ℂ)) (p : 0 < δ) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∃ t ∈ Icc c w.record.root, ∃ z : ℂ,
      dist z t < δ * (w.record.root-c) ∧ ∃ i < q-1, critical i z = 0 := by
  by_contra! v
  exact s (corridor_coverage p (v.mono fun _ ⟨w,u⟩ ↦
    ⟨w,fun t l z b i k ↦ u t l z (mem_ball.mp b) i k⟩)).2

end
end MandelbrotArea.Rigidity.Segment
