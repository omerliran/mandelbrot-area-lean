module

public import MandelbrotArea.EveryAngle
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A return on the colliding sheets acts by a rotation

Compare the finite set of d-th roots along exact markings
accumulating at the collision. Analytic uniqueness identifies the
corresponding germ. Its derivative is the return multiplier.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {a : ↑centers} {c p ω : ℂ} {m k d i : ℕ} {G φ Y : ℂ → ℂ}

@[expose] public def Rotate (c : ℂ) (d : ℕ) (Y : ℂ → ℂ) (i : ℕ) (ω : ℂ) :=
  ∀ᶠ u in 𝓝 (0:ℂ), point (c+u^d) (Y u) i = Y (ω*u)

namespace Coordinate
variable (s : Coordinate G c p d φ Y)
include s

public lemma rise (z : ℂ) (i : ℕ) :
    AnalyticAt ℂ (fun u : ℂ ↦ point (z+u^d) (Y u) i) 0 :=
  (an_move i _).comp ((analyticAt_const.add (analyticAt_id.fun_pow d)).prod s.analytic)

public lemma rotate_iff (i : ℕ) (ω : ℂ) :
    (∃ᶠ u in 𝓝[≠] (0:ℂ), point (c+u^d) (Y u) i = Y (ω*u)) ↔ Rotate c d Y i ω :=
  (s.rise c i).frequently_eq_iff_eventually_eq
    (s.analytic.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _))

public lemma fixed (v : Rotate c d Y i ω) : point c p i = p := by
  have e := v.self_of_nhds
  simpa only [s.base,zero_pow s.pos.ne',mul_zero,add_zero] using e

public lemma coefficient (l : 1 < d) (v : Rotate c d Y i ω) : mulAt c p i = ω := by
  have d0 : HasDerivAt (fun u : ℂ ↦ c+u^d) 0 0 := by
    refine ((hasDerivAt_pow d (0:ℂ)).const_add c).congr_deriv ?_
    rw [zero_pow (by omega : d-1 ≠ 0),mul_zero]
  have t := (an_move i (c,p)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (d0.prodMk s.analytic.differentiableAt.hasDerivAt)
    (Prod.ext (by simp [zero_pow s.pos.ne']) s.base.symm)
  have r := s.analytic.differentiableAt.hasDerivAt.comp_of_eq 0
    ((hasDerivAt_id' 0).const_mul ω) (mul_zero _).symm
  have e := t.unique (r.congr_of_eventuallyEq v)
  rw [split,dz_move] at e
  dsimp only at e
  rw [mul_zero,zero_add,mul_one,mul_comm (deriv Y 0)] at e
  exact mul_right_cancel₀ s.nonsingular e

end Coordinate

namespace Parametrizes
variable (h : Parametrizes a c p m k G) (s : Coordinate G c p d φ Y)
include h s

public lemma exact_near :
    ∃ᶠ u in 𝓝[≠] (0:ℂ), ExactMark (c+u^d) (Y u) (index a + 1) := by
  have t : Tendsto Prod.snd (𝓝 (c,p)) (𝓝 p) := continuousAt_snd
  have r := s.forth.comp t
  intro no
  have v := r.eventually (eventually_nhdsWithin_iff.mp no)
  obtain ⟨x,e,w,l,b,j⟩ := (h.approaching.and_eventually
    (h.unique.and ((t.eventually s.left).and ((r.eventually s.normal).and v)))).exists
  have u := w (quotient_zero h.divides e h.positive h.shorter)
  have f : φ x.2 ≠ 0 := by
    intro eq
    have xp : x.2 = p := l.symm.trans ((congrArg Y eq).trans s.base)
    have xc : x.1 = c := u.symm.trans ((congrArg G xp).trans h.base)
    rw [xc,xp] at e
    exact e.2 m h.positive h.shorter h.exact.1
  apply j f
  rw [← b,Function.comp_apply,l,u]
  exact e

public lemma return_rotation (ip : 0 < i) (fix : point c p i = p) (hi : i < index a + 1) :
    ∃ ω : ℂ, ω^d = 1 ∧ Rotate c d Y i ω := by
  let Z (u : ℂ) := point (c+u^d) (Y u) i
  have z : Z 0 = p := by simp [Z,s.base,zero_pow s.pos.ne',fix]
  have ct : Tendsto Z (𝓝[≠] 0) (𝓝 p) :=
    ((show Tendsto Z (𝓝 0) (𝓝 p) from z ▸ (s.rise c i).continuousAt)).mono_left
      nhdsWithin_le_nhds
  have ca : Tendsto (fun u : ℂ ↦ c+u^d) (𝓝[≠] 0) (𝓝 c) := by
    have r : Tendsto (fun u : ℂ ↦ c+u^d) (𝓝 (0:ℂ)) (𝓝 (c + (0:ℂ)^d)) :=
      tendsto_const_nhds.add (tendsto_id.pow d)
    rw [zero_pow s.pos.ne',add_zero] at r
    exact r.mono_left nhdsWithin_le_nhds
  have ctz := ca.prodMk_nhds ct
  let S := Polynomial.nthRootsFinset d (1:ℂ)
  have v : ∃ᶠ u in 𝓝[≠] (0:ℂ), ∃ ω ∈ S, Z u = Y (ω*u) := by
    apply (h.exact_near s).mp
    filter_upwards [ctz.eventually h.unique,ct.eventually s.left,
      (s.forth.comp ct).eventually s.normal,self_mem_nhdsWithin] with u g l r ne ex
    have w := g (quotient_zero h.divides (short_twice ex ip hi)
      h.positive h.shorter)
    change G (Z u) = c+u^d at w
    rw [Function.comp_apply,l,w] at r
    have v : u ≠ 0 := ne
    refine ⟨φ (Z u)/u,(Polynomial.mem_nthRootsFinset s.pos _).mpr ?_,?_⟩
    · rw [div_pow,← add_left_cancel r,div_self (pow_ne_zero _ v)]
    · rw [div_mul_cancel₀ _ v,l]
  obtain ⟨ω,l,t⟩ := S.finite_toSet.frequently_exists.mp v
  exact ⟨ω,(Polynomial.mem_nthRootsFinset s.pos _).mp l,(s.rotate_iff _ _).mp t⟩

end Parametrizes

end NeutralCycle

end
end MandelbrotArea.Periods
