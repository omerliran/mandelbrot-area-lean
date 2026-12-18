module

public import MandelbrotArea.JuliaLabels
public import MandelbrotArea.JuliaNearby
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform transfer to nearby dynamical planes

For a property on parameter-point pairs it suffices that the
property hold in a neighborhood of every bounded point over
the base parameter. A version for compact annuli controls
the seams between different choices of exit time.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip
variable {p a₀ c' : ℂ} {m : ℕ} {L : ℝ} {G H : ℂ → ℂ}

public lemma retract_punct (h : Recurrence.Nonrecurrent c)
    (o : IsOpen U) (l : IsClosed K) (d : K ⊆ U) :
    ∀ᶠ a in 𝓝 c, ∀ x ∈ body a, x ∈ K → retract c x ∈ U := by
  apply transfer_on l
  intro x m i
  exact ((h.shrinking.retract_cont).comp continuous_snd).continuousAt.eventually
    (o.eventually_mem (by change retract c x ∈ U; rw [retract_self m]; exact d i))

public lemma punctual (h : Recurrence.Nonrecurrent c)
    (u : U ∈ 𝓝 x) (m : x ∈ body c)
    (v : H (point c x i) = x) (t : ContinuousAt H (point c x i))
    (r : ∀ᶠ y in 𝓝 (point c x i), y ∈ body c → H y ∈ body c) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 (c,x),
      Link c U (retract c w.2) (H (retract c (point w.1 w.2 i))) := by
  have g := (h.shrinking.retract_cont).tendsto (point c x i)
  rw [retract_self (forward m i)] at g
  have l := link_near h m u
  have b := (h.shrinking.retract_cont).tendsto x
  rw [retract_self m] at b
  have d := g.comp ((point_continuous i).tendsto (c,x))
  have a := t.tendsto.comp d
  rw [v] at a
  filter_upwards [(b.comp (continuous_snd.tendsto (c,x))).eventually l,d.eventually r,
    a.eventually l] with w s i' f
  exact (s (h.shrinking.retract_mem w.2)).symm.trans (f (i' (h.shrinking.retract_mem _)))

public lemma seam (h : Recurrence.Nonrecurrent c)
    (o : IsOpen U) (l : IsClosed K) (d : K ⊆ U)
    (b : ∀ x ∈ K, H (point c x i) = x ∧ ContinuousAt H (point c x i) ∧
      ∀ᶠ y in 𝓝 (point c x i), y ∈ body c → H y ∈ body c) :
    ∀ᶠ a in 𝓝 c, ∀ x ∈ body a, x ∈ K →
      Link c U (retract c x) (H (retract c (point a x i))) :=
  transfer_on l fun _ m t ↦ punctual h (o.mem_nhds (d t)) m
    (b _ t).1 (b _ t).2.1 (b _ t).2.2

end
end MandelbrotArea.Periods.Renorm.Julia
