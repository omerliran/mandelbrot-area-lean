module

public import MandelbrotArea.SourceSymmetry
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A univalent chart after the first step

The inverse of the univalent last n steps takes the target disk chart
to an analytic injection with value c at zero. In source coordinates
the map is c + φ(z)² as a function of z².
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


@[expose] public def tailChart (c : ℂ) (n : ℕ) (U : Set ℂ) (ψ : ℂ → ℂ) :=
  invFunOn ((quad c)^[n]) (quad c '' U) ∘ ψ

namespace Charts

variable {c : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ} (h : Charts c n U V φ ψ)
include h

public lemma source_open : IsOpen U := by
  rw [← h.source.bij.image_eq]
  exact h.source.openImage disk isOpen_ball (Subset.rfl)

public lemma first_open : IsOpen (quad c '' U) := by
  simpa using iterate_open c 1 U h.source_open

public lemma reaches {w : ℂ} (hw : w ∈ disk) :
    ∃ a ∈ quad c '' U, (quad c)^[n] a = ψ w := by
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  have b := mem_ball_zero_iff.mp hw
  rw [norm_pow] at b
  have l : z ∈ disk := mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg z])
  exact ⟨_,⟨_,h.source.bij.mapsTo l,rfl⟩,(iterate_succ_apply _ n _).symm.trans (h.equation _ l)⟩

public lemma tail_equation {w : ℂ} (hw : w ∈ disk) :
    (quad c)^[n] (tailChart c n U ψ w) = ψ w := (invFunOn_pos (h.reaches hw)).2

public lemma tail_analytic : AnalyticOnNhd ℂ (tailChart c n U ψ) disk := by
  intro w hw
  obtain ⟨a,ha,he⟩ := h.reaches hw
  have b := inverse_analytic h.first_open h.tail_injective ha (iterate_entire c _ _ (mem_univ _))
  exact b.comp_of_eq (h.target.analytic w hw) he.symm

public lemma tail_inj : InjOn (tailChart c n U ψ) disk := by
  intro w hw y hy e
  apply h.target.bij.injOn hw hy
  rw [← h.tail_equation hw,← h.tail_equation hy,e]

public lemma tail_value {z : ℂ} (hz : z ∈ disk) :
    tailChart c n U ψ (z^2) = quad c (φ z) := by
  have a := h.equation z hz
  rw [iterate_succ_apply] at a
  rw [tailChart,comp_apply,← a]
  exact h.tail_injective.leftInvOn_invFunOn ⟨_,h.source.bij.mapsTo hz,rfl⟩

public lemma tail_zero : tailChart c n U ψ 0 = c := by
  simpa [quad,h.center] using h.tail_value center_mem

public lemma tail_deriv :
    dyn c n * deriv (tailChart c n U ψ) 0 = deriv ψ 0 := by
  have t : ((quad c)^[n] ∘ tailChart c n U ψ) =ᶠ[𝓝 0] ψ := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w hw
    exact h.tail_equation hw
  have e := t.deriv_eq
  rw [deriv_comp _ (iterate_entire c _ _ (mem_univ _)).differentiableAt
    (h.tail_analytic 0 center_mem).differentiableAt,h.tail_zero,(state c c n).2.deriv] at e
  exact e

end Charts

end
end MandelbrotArea.Periods.Renorm
