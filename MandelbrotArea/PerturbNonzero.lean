module

public import MandelbrotArea.PerturbPhases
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
# Transversality at a nonzero attracting multiplier for small analytic perturbations
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

public theorem Inside.incompatible (h : Inside F k a x) (j : mult F k a x ≠ 0)
    (t : Tendsto (fun n ↦ track F a (k*n)) atTop (𝓝 x))
    (d : ∀ i : Fin k, ∃ u b : ℂ,
      Tendsto (fun n ↦ (speed F a (k*n+i.val)-u) /
        (sample F k a i n - (act F a)^[i.val] x)) atTop (𝓝 b)) : False := by
  let S := range (track F a)
  let V := speed F a ∘ invFun (track F a)
  have c := h.capture.1
  have p := h.inject j
  have e (i : ℕ) : V (track F a i) = speed F a i :=
    congrArg (speed F a) (leftInverse_invFun p i)
  have v : V 0 = 0 := (e 0).trans (speed_zero F a)
  have post : Post F a S := by
    refine ⟨h.small,h.param,⟨0,rfl⟩,?_,?_,?_⟩
    · rintro _ ⟨n,rfl⟩; exact c.bound n
    · rintro _ ⟨n,rfl⟩; exact ⟨_,next_track F a n⟩
    · rintro _ ⟨i,rfl⟩ _ ⟨m,rfl⟩ eq
      rw [← next_track,← next_track] at eq
      exact congrArg _ (Nat.succ.inj (p eq))
  have w : Tangent F a S V := by
    refine ⟨v,?_⟩
    rintro _ ⟨i,rfl⟩
    rw [← next_track,e,e,c.next_speed]
  let _ : Nonempty (Fin k) := ⟨⟨0,h.pos⟩⟩
  apply post.obstruction w
  apply (h.spirals j t).approximate v
  intro i
  simpa only [sample,e] using d i

namespace Moving
variable (h : Moving F k a f)
include h

public lemma ratio (j : mult F k a (f a) ≠ 0)
    (d : deriv (fun t ↦ mult F k t (f t)) a = 0)
    (i : Fin k) (b : Approach (sample F k a i) (f a)) :
    ∃ u : ℂ, Tendsto (fun n ↦ (speed F a (k*n+i.val) - deriv f a) /
      (sample F k a i n-f a)) atTop (𝓝 u) := by
  let Z := fun (n : ℕ) (s : ℂ) ↦ sample F k s i n-f s
  have q (n) : AnalyticAt ℂ (fun s ↦ sample F k s i n) a :=
    h.inside.capture.1.path _
  have p (n) : AnalyticAt ℂ (Z n) a := (q n).sub h.analytic
  have v (n) : deriv (Z n) a = speed F a (k*n+i.val) - deriv f a :=
    ((q n).differentiableAt.hasDerivAt.fun_sub h.analytic.differentiableAt.hasDerivAt).deriv
  have t : Tendsto (fun n ↦ Z n a) atTop (𝓝 0) := by
    simpa only [Z,sub_self] using b.limit.sub_const (f a)
  have l (n) : Z n a ≠ 0 := sub_ne_zero.mpr (b.miss n)
  obtain ⟨r,_,u,w⟩ := b.shrink
  have m (n : ℕ) : ∀ᶠ s in 𝓝 a, Z (n+1) s = around F k f (s,Z n s) :=
    Eventually.of_forall fun s ↦ by simp only [Z,around,sub_add_cancel,next_sample]
  obtain ⟨x,y⟩ := (h.centered j d).limit p t l u w m
  simp only [v] at y
  exact ⟨x,y⟩

public theorem nonzero (j : mult F k a (f a) ≠ 0) :
    deriv (fun t ↦ mult F k t (f t)) a ≠ 0 := by
  intro d
  obtain ⟨m,t⟩ := h.inside.synchronize
  have b := h.rotate m
  have z : mult F k a ((act F a)^[m] (f a)) ≠ 0 := by rw [h.inside.weight];exact j
  have e := (h.weight j m).deriv_eq.trans d
  apply b.inside.incompatible z t
  intro i
  have l := b.rotate i
  have q : mult F k a ((act F a)^[i.val] ((act F a)^[m] (f a))) ≠ 0 :=
    by rw [(h.inside.rotate m).weight];exact z
  exact ⟨_,l.ratio q ((b.weight z i).deriv_eq.trans e) i (b.inside.approaches z t i)⟩

end Moving

end
end MandelbrotArea.Periods.Perturbation
