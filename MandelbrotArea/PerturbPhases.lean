module

public import MandelbrotArea.PerturbCapture
public import MandelbrotArea.PerturbBranch
public import MandelbrotArea.PerturbSpirals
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
# All phases of a captured critical orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

@[expose] public def sample (F : ℂ × ℂ → ℂ) (k : ℕ) (a : ℂ) (i : Fin k) (n : ℕ) :=
  track F a (k*n+i.val)

public lemma shifts (F : ℂ × ℂ → ℂ) (a : ℂ) (i j : ℕ) :
    track F a (i+j) = (act F a)^[i] (track F a j) :=
  iterate_add_apply _ _ _ _

public lemma next_sample (F : ℂ × ℂ → ℂ) (a : ℂ) (i : Fin k) (n : ℕ) :
    sample F k a i (n+1) = (act F a)^[k] (sample F k a i n) := by
  unfold sample
  rw [Nat.mul_succ,Nat.add_comm (k*n),add_assoc,shifts]

namespace Inside
variable (h : Inside F k a x)
include h

public lemma synchronize :
    ∃ j, Tendsto (fun n ↦ track F a (k*n)) atTop (𝓝 ((act F a)^[j] x)) := by
  obtain ⟨N,u⟩ := h.capture.2
  let j := k*N-N
  refine ⟨j,(tendsto_add_atTop_iff_nat N).mp ?_⟩
  apply (((h.slice j).continuousAt.tendsto).comp u).congr'
  refine Eventually.of_forall fun n ↦ ?_
  change (act F a)^[j] (track F a (k*n+N)) = track F a (k*(n+N))
  rw [← shifts,Nat.mul_add,show j + (k*n+N) = k*n+k*N by
    unfold j; have := Nat.le_mul_of_pos_left N h.pos;omega]

public lemma excludes (b : mult F k a x ≠ 0) : x ∉ range (track F a) := by
  rintro ⟨i,rfl⟩
  have e : track F a (k+i) = track F a i := (shifts F a k i).trans h.fixed
  exact (Nat.ne_of_gt (Nat.lt_add_of_pos_left h.pos)) (h.inject b e)

public lemma approaches (b : mult F k a x ≠ 0)
    (t : Tendsto (fun n ↦ track F a (k*n)) atTop (𝓝 x)) (i : Fin k) :
    Approach (sample F k a i) ((act F a)^[i.val] x) := by
  have y := h.rotate i
  have d : Tendsto (sample F k a i) atTop (𝓝 ((act F a)^[i.val] x)) := by
    apply ((h.slice i).continuousAt.tendsto.comp t).congr'
    exact Eventually.of_forall fun n ↦ by
      dsimp only [comp_apply,sample]
      rw [← shifts,Nat.add_comm i.val]
  obtain ⟨r,p,q,l⟩ := inside_factor (y.slice k) y.fixed y.attracting
  refine ⟨d,fun n e ↦ y.excludes (by rw [h.weight];exact b) ⟨_,e⟩,r,p,q,?_⟩
  filter_upwards [d.eventually l] with n hn
  rw [next_sample]
  exact hn

public lemma spirals (b : mult F k a x ≠ 0)
    (t : Tendsto (fun n ↦ track F a (k*n)) atTop (𝓝 x)) :
    Spirals (range (track F a)) (sample F k a) (fun i ↦ (act F a)^[i.val] x) := by
  have j := h.inject b
  refine ⟨?_,⟨0,rfl⟩,?_,?_,h.approaches b t,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨n,rfl⟩
      exact mem_iUnion.mpr ⟨⟨n%k,Nat.mod_lt n h.pos⟩,n/k,
        congrArg _ (Nat.div_add_mod n k)⟩
    · exact iUnion_subset fun i _ ⟨n,e⟩ ↦ ⟨k*n+i.val,e⟩
  · rintro _ ⟨n,rfl⟩
    exact h.capture.1.bound n
  · intro i m n e
    exact Nat.eq_of_mul_eq_mul_left h.pos (Nat.add_right_cancel (j e))
  · intro i n e
    have a : InjOn (fun m : ℕ ↦ (act F a)^[m] x) (Iio k) := by
      rw [← h.exact];exact iterate_injOn_Iio_minimalPeriod
    exact Fin.ext (a i.isLt n.isLt e)
  · intro i
    exact (h.rotate i).excludes (by rw [h.weight];exact b)
  · intro i n e
    apply disjoint_left.mpr
    rintro _ ⟨m,rfl⟩ ⟨l,v⟩
    have q : k*l+n.val = k*m+i.val := j v
    have p := congrArg (· % k) q
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt n.isLt] at p
    exact e (Fin.ext p.symm)

end Inside

end
end MandelbrotArea.Periods.Perturbation
