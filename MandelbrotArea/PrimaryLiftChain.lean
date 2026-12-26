module

public import MandelbrotArea.PrimaryLiftRealize
public import MandelbrotArea.PrimaryLiftDeep
public import MandelbrotArea.PrimaryLiftInvariant
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Primary chains as lifts of a single middle path
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}


/-- A chain of marked lifts. At every step one is free to choose
representatives, as well as the branch when there is a choice. -/
public inductive Pulls (m : ℕ) (c : ℂ) (P : ℂ ≃ₜ ℂ) (γ : C(I,ℂ)) : ℕ → C(I,ℂ) → Prop
  | zero : Pulls m c P γ 0 γ
  | step {n : ℕ} {η ζ : C(I,ℂ)} :
    Pulls m c P γ n η → Primary m c P η ζ → Pulls m c P γ (n+1) ζ

public theorem Pulls.horizontal (w : Pulls m c P γ n η)
    (v : Horizontal (labels m c) γ) : Horizontal (labels m c) η := by
  cases w with
  | zero => exact v
  | step _ y => exact y.finish

/-- No iterate of a lift over the complement can meet the cores. -/
public theorem Tower.over_avoids (h : Tower b m c ψ φ s G) (p : 0 < m)
    (r : ∀ t, γ t ∉ cores m c ψ φ s G) (q : Over c n η γ) :
    ∀ t, η t ∉ cores m c ψ φ s G := by
  intro v y
  apply r v
  rw [← q v]
  exact (h.omitted p).forward.iterate n y

/-- Replace each marked lift so the middle is an honest iterate lift
of one fixed path, and both ends stay in disks of the required depth.
One can push below all previously used pieces at each finite step. -/
public theorem Tower.represent_chain (h : Tower b m c ψ φ s G) (p : 0 < m)
    (a : Push m c (interior (piece m c ψ φ s G 0 0)) P)
    (w : Pulls m c P γ n η) {γ₀ : C(I,ℂ)} (base : Same (labels m c) γ γ₀)
    (r : Ready m c ψ φ s G γ₀ t u) :
    ∃ ξ, Same (labels m c) η ξ ∧ Tails m c ψ φ s G ξ t u (fun i => turns m i n) ∧
      Over c n (ξ.comp (clip t u)) (γ₀.comp (clip t u)) := by
  induction w with
  | zero =>
    refine ⟨γ₀,base,⟨?_,?_⟩,fun _ => rfl⟩
    · intro i e x
      rw [turns_zero e]
      exact r.tails.left i e x
    · intro i e x
      rw [turns_zero e]
      exact r.tails.right i e x
  | @step k β ν _ y ih =>
    obtain ⟨ρ,o,v,f⟩ := ih
    obtain ⟨Q,d,fix,map⟩ := h.deep_push k (h.over_avoids p r.middle f)
    obtain ⟨ζ,z,e⟩ := h.realize p a d y o
    refine ⟨ζ,z,h.pull_tails p d map e v,?_⟩
    intro w
    have eq : quad c ((ζ.comp (clip t u)) w) = (ρ.comp (clip t u)) w :=
      Q.injective ((DFunLike.congr_fun e (clip t u w)).trans (fix w).symm)
    rw [iterate_succ_apply,eq,f w]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
