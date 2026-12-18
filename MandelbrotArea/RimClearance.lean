module

public import MandelbrotArea.RimRadius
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
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One simultaneous preimage-free disk for every prefix of a selected return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity


/-- The last iterate as well as every earlier iterate misses zero on
the disk in the dynamical plane. -/
public structure ClearDisk (c : ℂ) (n : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  inj : InjOn ((quad c)^[n]) (ball c r)
  avoids : ∀ j ≤ n, ∀ y ∈ ball c r, (quad c)^[j] y ≠ 0

variable {w : ℝ}

@[expose] public def unit (C τ σ : ℝ) := fraction C τ σ / 4194304

public lemma Saving.unit_pos (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    0 < unit C τ σ := div_pos (d.fraction_pos q u) (by norm_num)

public lemma Chart.univalent (h : Chart c R i f g) :
    InjOn ((quad c)^[i]) (g '' disk) := by
  rintro _ ⟨x,k,rfl⟩ _ ⟨y,l,rfl⟩ t
  rw [h.solves _ k,h.solves _ l] at t
  rw [h.target.inj k l t]

public lemma Chart.noncritical (h : Chart c R i f g) (l : j < i) {z : ℂ}
    (s : z ∈ g '' disk) : (quad c)^[j] z ≠ 0 := by
  obtain ⟨x,u,rfl⟩ := s
  intro t
  have k := h.slope u
  rw [show mulAt c (g x) i = 0 from precritical_zero l t,norm_zero,zero_mul] at k
  exact (norm_pos_iff.mpr (h.target.inj.deriv_ne_zero isOpen_ball u (h.target.ana _ u))).ne k

public lemma mark_disk (v : ℂ) :
    ball v (‖v‖*(1-‖v‖)) ⊆ disk ∧ 0 ∉ ball v (‖v‖*(1-‖v‖)) := by
  refine ⟨ball_subset_ball' ?_,?_⟩
  · rw [dist_zero_right]
    nlinarith only [sq_nonneg (1-‖v‖)]
  rw [mem_ball,dist_zero_left]
  nlinarith only [sq_nonneg ‖v‖]

public theorem Buffered.clearDisk (h : Buffered c i f g v R τ σ α C w)
    (s : InfiniteReturns c) (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    ClearDisk c i (unit C τ σ * w * ‖critical i c‖^2) := by
  have p := d.unit_pos q u
  have y := h.pos
  have t := h.toVisit
  obtain ⟨a,b⟩ := mark_disk v
  let V := ball v (‖v‖*(1-‖v‖))
  have z : ball c (unit C τ σ * w * ‖critical i c‖^2) ⊆ g '' V := by
    apply Subset.trans _ (koebe_quarter' (h.chart.source.ana.mono a) (h.chart.source.inj.mono a))
    rw [h.here]
    apply ball_subset_ball
    unfold unit
    have k := d.fraction_pos q u
    linarith only [mul_le_mul_of_nonneg_right (h.radius d q u) (norm_nonneg v),
      mul_le_mul_of_nonneg_left t.relative (mul_nonneg k.le y.le)]
  have m := z.trans (image_mono a)
  refine ⟨by have := norm_pos_iff.mpr (s.no_center i); positivity,
    h.chart.univalent.mono m,?_⟩
  intro j l x jx
  rcases l.eq_or_lt with rfl|l
  · intro e
    obtain ⟨b',v',rfl⟩ := z jx
    rw [h.chart.solves _ (a v')] at e
    have k := h.chart.target.inj (a v') Charts.center_mem (e.trans h.chart.base.symm)
    exact b (k ▸ v')
  exact h.chart.noncritical l (m jx)

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
