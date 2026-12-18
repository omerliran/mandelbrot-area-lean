module

public import MandelbrotArea.RimReturnEnergyBound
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Coverage from bounded weighted moments of signed prefixes
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

variable {b A L : ℝ}

/-- The weighted absolute moment estimate only where the phase
decreases steeply. -/
@[expose] public def MomentTest (q : ℕ) (b a K L : ℝ) :=
  ∀ t ∈ Ioo b a, L < (a-b)*D q (q-1) t^2*H q (q-1) t →
    energy q (q-1) t ≤ K*|D q (q-1) t|^3*H q (q-1) t^2

public theorem MomentTest.test (w : Row c q) (u : 1 < q) (p : b ∈ Ico c w.record.root)
    (k : 0 ≤ K) (l : 0 ≤ L) (h : MomentTest q b w.record.root K L) :
    Test q b w.record.root (2*(10245*K+1024*K^2)) L := by
  intro t m y
  have f := pos_of_mul_pos_right (l.trans_lt y)
    (mul_nonneg (sub_nonneg.mpr p.2.le) (sq_nonneg _))
  have v := curvature_bound w u ⟨p.1.trans m.1.le,m.2.le⟩ k f (h t m y)
  linarith only [v,neg_le_abs (E q (q-1) t)]

public theorem moment_coverage (k : 0 ≤ K) (l : 0 ≤ L) (a : 0 < A)
    (p : ∃ᶠ q in atTop, ∃ w : Row c q, ∃ b ∈ Ico c w.record.root,
      w.record.root-c ≤ A*(w.record.root-b) ∧ MomentTest q b w.record.root K L) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  refine test_coverage (show 0 ≤ 2*(10245*K+1024*K^2) by positivity) l a ?_
  refine (p.and_eventually (eventually_gt_atTop 1)).mono ?_
  rintro q ⟨⟨w,b,m,d,h⟩,u⟩
  exact ⟨w,b,m,d,h.test w u m k l⟩

public theorem moment_failure (h : ¬ Ample (c:ℂ)) (k : 0 ≤ K) (l : 0 ≤ L) (a : 0 < A) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∀ b ∈ Ico c w.record.root,
      w.record.root-c ≤ A*(w.record.root-b) → ∃ t ∈ Ioo b w.record.root,
      L < (w.record.root-b)*D q (q-1) t^2*H q (q-1) t ∧
      K*D q (q-1) t^2*H q (q-1) t^2 < -2*E q (q-1) t ∧
      K*|D q (q-1) t|^3*H q (q-1) t^2 < energy q (q-1) t := by
  have f := test_failure h (show 0 ≤ 2*(10245*K+1024*K^2) by positivity) l a
  filter_upwards [f,eventually_gt_atTop 1] with q v u
  intro w b m d
  obtain ⟨t,r,y,s⟩ := v w b m d
  refine ⟨t,r,y,lt_of_le_of_lt ?_ s,?_⟩
  · gcongr
    nlinarith
  by_contra! e
  have i := pos_of_mul_pos_right (l.trans_lt y)
    (mul_nonneg (sub_nonneg.mpr m.2.le) (sq_nonneg _))
  have j := curvature_bound w u ⟨m.1.trans r.1.le,r.2.le⟩ k i e
  linarith only [s,j,neg_le_abs (E q (q-1) t)]

end Inverse

end
end MandelbrotArea.Rigidity.Segment
