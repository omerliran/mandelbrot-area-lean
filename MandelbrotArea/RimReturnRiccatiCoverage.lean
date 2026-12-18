module

public import MandelbrotArea.RimReturnRiccati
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
# Coverage from bounded curvature only at steep slopes on a terminal interval
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

variable {b L A u : ℝ}

/-- The test may be applied on any terminal subinterval of at least
a 1/A fraction of the distance to the center. -/
public theorem test_coverage (k : 0 ≤ K) (l : 0 ≤ L) (a : 0 < A)
    (p : ∃ᶠ q in atTop, ∃ w : Row c q, ∃ b ∈ Ico c w.record.root,
      w.record.root-c ≤ A*(w.record.root-b) ∧ Test q b w.record.root K L) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  obtain ⟨f,m,h⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp p)
  have u (i) : ∃ U : ↑components,
      period U = f i ∧ score (c:ℂ) U ≤ (2*(A*threshold K L))^2 := by
    obtain ⟨w,b,e,d,s⟩ := h i
    exact s.score w e k l d a
  choose U v y using u
  have j : Injective U := fun i k e ↦ m.injective
    ((v i).symm.trans ((congrArg period e).trans (v k)))
  exact ⟨(h 0).choose.infinite.infinite.exceptional_mem,
    ample_of_scores U j (K:=(2*(A*threshold K L))^2) (by unfold threshold;positivity) fun i ↦
      (y i).trans (le_mul_of_one_le_right (by positivity) (by simp))⟩

public theorem test_failure (h : ¬ Ample (c:ℂ)) (k : 0 ≤ K) (l : 0 ≤ L) (a : 0 < A) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∀ b ∈ Ico c w.record.root,
      w.record.root-c ≤ A*(w.record.root-b) → ∃ t ∈ Ioo b w.record.root,
      L < (w.record.root-b)*D q (q-1) t^2*H q (q-1) t ∧
      K*D q (q-1) t^2*H q (q-1) t^2 < -2*E q (q-1) t := by
  have g := not_frequently.mp (fun p ↦ h (test_coverage k l a p).2)
  filter_upwards [g] with q e
  intro w b m d
  by_contra! p
  exact e ⟨w,b,m,d,p⟩

end Inverse

end
end MandelbrotArea.Rigidity.Segment
