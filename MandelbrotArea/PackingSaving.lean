module

public import MandelbrotArea.PackingFamily
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Improving the weight on one child
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


namespace Packing

variable {I J : Finset ℕ}

variable {F : ℕ → ℂ → ℂ} {P : ℕ → ℂ} {W : ℕ → ℝ}
variable {L : ℕ → Index} {A : Index}

namespace Patch
variable (h : Patch I F P W c R)
include h

public lemma triangle (b : i ∈ I) (k : j ∈ I) (m : 15*R/16 ≤ dist (F i 0) (F j 0))
    (d : gap F P i ≤ 2*(R/64)) :
    dist (F j 0) (P i) ∈ Icc (7*R/8) (13*R/8) := by
  unfold gap at d
  have p := h.pos
  constructor
  · linarith [dist_triangle (F i 0) (P i) (F j 0),dist_comm (F j 0) (P i)]
  linarith [dist_triangle (F j 0) (F i 0) (P i),small_diam (h.inside j k) (h.inside i b)]

public lemma save (d : Split I F c R L) (g : Gain a 2 (1/100)) :
    ∃ A, Patch (fine F P R (group I L A)) F P (fun i ↦ W i / a) (part c R A) (R/64) := by
  obtain ⟨A,e,t⟩ := favor (group I L) (group_disjoint _ _)
  have u := h.next d A
  refine ⟨A,u.pos,u.sheet,u.mark,u.avoids,u.nearest,u.inside,u.short,
    fun _ l ↦ div_nonneg (u.nn _ l) g.pos.le,?_⟩
  intro i l
  obtain ⟨b,m⟩ := Finset.mem_filter.mp l
  obtain ⟨B,q,C,r,x,y,z,j,v,k,w,o,p⟩ := t i b
  have c₁ := (Finset.mem_filter.mp b).1
  have c₂ := (Finset.mem_filter.mp v).1
  have c₃ := (Finset.mem_filter.mp w).1
  have s := far h.pos e q x.symm (d.sub b) (d.sub v)
  have m' := far h.pos e r y.symm (d.sub b) (d.sub w)
  have f := far h.pos q r z (d.sub v) (d.sub w)
  exact (h.reaches _ c₁).reduce g (h.sheet _ c₁) (h.mark _ c₁) h.pos
    (m.trans (by linarith [h.pos])) (h.triangle c₁ c₂ s m) (h.triangle c₁ c₃ m' m)
    f (h.avoids _ c₁ _ c₂ o) (h.avoids _ c₁ _ c₃ p)

end Patch

end Packing

end
end MandelbrotArea.Univalent
