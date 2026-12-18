module

public import MandelbrotArea.RimReturnNearestRadius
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
# Holomorphic inverse branches on a full real return interval
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

variable {A B R x m : ℝ} {g : ℂ → ℂ}

public theorem Strip.univalent (r : Strip t q z) (p : 0 < i) (u : i ≤ q)
    (h : Strip.Window t q z i A B) :
    ∃ g : ℂ → ℂ, g (Q t i) = t ∧ ∀ z ∈ Doubling.round A B,
      (quad (t:ℂ))^[i-1] (g z) = z ∧ AnalyticAt ℂ g z := by
  induction i,p using Nat.le_induction generalizing A B with
  | base =>
    exact ⟨id,by simp [Q,quad],fun _ _ ↦ ⟨rfl,analyticAt_id⟩⟩
  | succ i p ih =>
    obtain ⟨L,R,b,v⟩ := h.pull r p u
    have k := b.inside (endpoints _ _ _).1
    obtain ⟨g,gv,gd⟩ := v.inverse k.1 k.2
    obtain ⟨f,fv,fd⟩ := ih (Nat.le_of_succ_le u) b
    refine ⟨f ∘ g,?_,fun z hz ↦ ?_⟩
    · rw [Q_next,comp_apply,show Q t i ^2+t = realMap t (Q t i) from rfl,gv,fv]
    · obtain ⟨j,y,a⟩ := gd z hz
      obtain ⟨k1,k2⟩ := fd (g z) j
      refine ⟨?_,k2.comp a⟩
      rw [Nat.add_sub_cancel,← Nat.sub_add_cancel p,iterate_succ_apply',comp_apply,k1,y]

public lemma Strip.chart (r : Strip t q z) (p : |Q t q| < R)
    (u : 3*R^2 ≤ 4*(z.re-t)) :
    ∃ g, CentralInverse (t:ℂ) (q-1) R g ∧ g (Q t q) = t := by
  obtain ⟨g,a,h⟩ := r.univalent r.track.pos le_rfl (r.symmetric p u)
  rw [Doubling.round_center] at h
  exact ⟨g,⟨(abs_nonneg _).trans_lt p,fun _ e ↦ (h _ e).2,fun _ e ↦ (h _ e).1⟩,a⟩

@[expose] public def size (t : ℝ) (q : ℕ) (z : ℂ) :=
  max |Q t q| (Real.sqrt (z.re-t))

public lemma larger (w : Row c q) (e : t ∈ Ico c w.record.root) :
    |Q t q| < 23/20*size t q z := by
  have p := abs_pos.mpr (w.along e).nonzero
  have b : |Q t q| ≤ size t q z := le_max_left _ _
  linarith only [p,b]

public theorem enlarged (w : Row c q) (e : t ∈ Ico c w.record.root) (s : Shadow t q z) :
    ∃ g, CentralInverse (t:ℂ) (q-1) (23/20*size t q z) g ∧ g (Q t q) = t := by
  have r := w.along e
  have b := above_parameter w e
  rw [start s w.pos] at b
  have p := sub_pos.mpr b
  rcases le_total |Q t q| (Real.sqrt (z.re-t)) with a|a
  · have l := Real.sq_sqrt p.le
    have u := (pow_le_pow_left₀ (abs_nonneg _) a 2).trans_eq l
    apply (Strip.of_row w e s u).chart (larger w e)
    rw [size,max_eq_right a,mul_pow,l]
    linarith only [p]
  have u := (Real.sq_sqrt p.le).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2)
  obtain ⟨g,d,h⟩ := r.inverse (by norm_num : (1:ℝ) < 23/20)
    (fun _ ↦ r.padded (crossing r s b.le u))
  rw [size,max_eq_left a]
  have y := abs_pos.mpr r.nonzero
  exact ⟨g,⟨by positivity,fun _ l ↦ (h _ l).2,fun _ l ↦ (h _ l).1⟩,d⟩

end Inverse

end
end MandelbrotArea.Rigidity.Segment
