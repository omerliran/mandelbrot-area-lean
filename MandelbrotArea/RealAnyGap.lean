module

public import MandelbrotArea.RealMeeting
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
# Any fixed improvement over the distances to shorter-period centers suffices on the real line
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

open Renorm.Visits.Punctures.Contacts

variable {δ : ℝ}

/-- For any positive relative gap the score bound is independent of the period. -/
public theorem ahead_estimate (p : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ {c : ℝ} {q : ℕ} (w : Row c q), ahead w δ →
      ∃ H : ↑components, period H = q ∧ score c H ≤ T := by
  obtain ⟨T,s,u⟩ := meeting_estimate p (show (0:ℝ) < 128 by norm_num)
  refine ⟨T,s,fun w h ↦ ?_⟩
  simpa only [Nat.sub_add_cancel w.pos] using
    u w.infinite.infinite.exceptional_mem.2 (meeting w p h)

public theorem ahead_coverage (p : 0 < δ)
    (v : ∃ᶠ q in atTop, ∃ w : Row c q, ahead w δ) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  obtain ⟨T,s,t⟩ := ahead_estimate p
  obtain ⟨_,w,_⟩ := v.exists
  refine ⟨w.infinite.infinite.exceptional_mem,Visits.infinite_scores s ?_⟩
  intro k
  have m := (k.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨q,⟨w,f⟩,y⟩ := (v.and_eventually m).exists
  obtain ⟨H,j,e⟩ := t w f
  exact (y H e).ne j

public theorem ahead_obstruction (s : ¬Ample (c:ℂ)) (p : 0 < δ) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∃ z : ℂ,
      dist z c < (1+δ) * dist (c:ℂ) (w.record.root:ℂ) ∧ ∃ i < q-1, critical i z = 0 := by
  by_contra! t
  exact s (ahead_coverage p (t.mono fun _ ⟨w,u⟩ ↦
    ⟨w,fun z b i l ↦ u z (mem_ball.mp b) i l⟩)).2

public theorem obstruction_at_root (s : ¬Ample (c:ℂ)) (p : 0 < δ) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∃ z : ℂ,
      dist z (w.record.root:ℂ) < (2+δ) * dist (c:ℂ) (w.record.root:ℂ) ∧
      ∃ i < q-1, critical i z = 0 := by
  filter_upwards [ahead_obstruction s p] with q h w
  obtain ⟨z,k,i⟩ := h w
  exact ⟨z,by linarith only [k,dist_triangle z (c:ℂ) (w.record.root:ℂ)],i⟩

end
end MandelbrotArea.Rigidity.Segment
