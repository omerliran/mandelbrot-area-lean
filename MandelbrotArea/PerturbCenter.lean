module

public import MandelbrotArea.PerturbOrbit
public import MandelbrotArea.PerturbInterpolation
public import Mathlib.Dynamics.PeriodicPts.Lemmas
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
# Every confined center of a small analytic perturbation is simple
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

public lemma speed_zero (F : ℂ × ℂ → ℂ) (a : ℂ) : speed F a 0 = 0 :=
  (hasDerivAt_const a (0:ℂ)).deriv

public theorem center (h : Confined F a 0) (d : 0 < k)
    (e : minimalPeriod (act F a) 0 = k) : speed F a k ≠ 0 := by
  intro l
  have o : IsPeriodicPt (act F a) k 0 := e ▸ isPeriodicPt_minimalPeriod _ _
  have j : InjOn (track F a) (Iio k) := by rw [← e]; exact iterate_injOn_Iio_minimalPeriod
  let S := track F a '' Iio k
  let V := speed F a ∘ invFunOn (track F a) (Iio k)
  have v (i) (hi : i < k) : V (track F a i) = speed F a i :=
    congrArg (speed F a) (j.leftInvOn_invFunOn (show i ∈ Iio k from hi))
  have z : V 0 = 0 := (v _ d).trans (speed_zero F a)
  have s : 0 ∈ S := ⟨0,d,rfl⟩
  have sub : S ⊆ periodicPts (act F a) := by
    rintro x ⟨i,_,rfl⟩
    exact mk_mem_periodicPts d (o.apply_iterate i)
  have p : Post F a S := by
    refine ⟨h.small,h.param,s,?_,?_,(bijOn_periodicPts _).injOn.mono sub⟩
    · rintro _ ⟨i,_,rfl⟩; exact h.bound i
    · rintro _ ⟨i,hi,rfl⟩
      rw [← next_track]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt (mem_Iio.mp hi)) with q|q
      · exact ⟨_,q,rfl⟩
      · rw [show i+1=k from q,show track F a k = 0 from o]
        exact s
  apply finite_rigidity (V:=V) p ((finite_Iio k).image _)
  refine ⟨z,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  rw [← next_track,v i hi,← h.next_speed]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (mem_Iio.mp hi)) with q|q
  · exact v _ q
  rw [show i+1=k from q,l,show track F a k = 0 from o,z]

end
end MandelbrotArea.Periods.Perturbation
