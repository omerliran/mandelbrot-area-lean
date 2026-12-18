module

public import MandelbrotArea.SurgeryFiniteSheetBounds
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Allow a bounded number of collisions on each marked branch independently
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FiniteSheet

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Contacts Rigidity


@[expose] public def Sites (c : ℂ) (R : ℝ) (p q : ℕ) (g : ℂ → ℂ) :=
  ∃ I : Finset ℂ, I.card ≤ q ∧ ∀ z ∈ ball c R, critical p z = g z → z ∈ I

public structure Cloud (c : ℂ) (H : ↑components) (m : ℕ) (δ : ℝ) (q : ℕ) : Prop where
  short : m < period H
  nearest : Cluster.Nearest c (period H+m) H
  initial : Schottky.clear c ((1+δ)*dist c (central H).val) (period H-1)
  sites : ∀ i < m, ∀ g, Pull c ((1+δ)*dist c (central H).val) i g →
    Sites c ((1+δ)*dist c (central H).val) (period H) q g

namespace Cloud
variable (U₀ : Cloud c H m δ q)
include U₀

public lemma first :
    Younger.Only c H δ 0 := by
  intro G v l
  rw [Nat.add_zero] at v
  by_contra e
  have b : (central G).val ∈ ball c ((1+δ)*dist c (central H).val) := by
    rwa [mem_ball,dist_comm]
  exact U₀.initial _ b _ (by have := period_pos G; omega) (central_hit G).hit

public lemma inside (h : x ∈ ball c (dist c (central H).val))
    (b : i < period H+m) : critical i x ≠ 0 := by
  intro t
  obtain ⟨G,rfl,k⟩ := LocalSize.hit t
  rw [mem_ball,dist_comm] at h
  exact h.not_ge (U₀.nearest.2 G ((Nat.le_of_dvd (Nat.succ_pos _) k).trans b))

public lemma gap (s : c ∉ attracting) (e : 0 < δ) (k : δ ≤ 1)
    (b : i < m) (g₀ : Pull c ((1+δ)*dist c (central H).val) i g)
    (x₀ : x ∈ ball c (2*(δ*dist c (central H).val/20))) :
    critical (period H) x ≠ g x := by
  have d := center_dist_pos s H
  have l := mul_le_mul_of_nonneg_right k d.le
  have y := ball_subset_ball (by linarith only [l,d] :
    2*(δ*dist c (central H).val/20) ≤ dist c (central H).val) x₀
  have z := ball_subset_ball
    (le_mul_of_one_le_left d.le (by linarith only [e] : 1 ≤ 1+δ)) y
  intro w
  apply U₀.inside y (Nat.add_lt_add_left b (period H))
  rw [critical_eq,add_comm,iterate_add_apply,← critical_eq,w]
  exact g₀.ends _ z

end Cloud

end FiniteSheet

end
end MandelbrotArea.Periods.Surgery
