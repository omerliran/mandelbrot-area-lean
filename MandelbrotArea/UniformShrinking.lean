module

public import MandelbrotArea.ShrinkingDisks
public import MandelbrotArea.BoundedLevels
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
# A single scale for all pullbacks with bounded targets

After fixing a compact set of possible centers one radius works
simultaneously at every center. The scale is independent of the
tolerance for the inverse images.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

@[expose] public def SmallPreimages (c : ℂ) (K : Set ℂ) (δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y ∈ K, ∀ S, IsPreconnected S →
    MapsTo (fun z ↦ point c z n) S (ball y δ) → ∀ x ∈ S, ∀ z ∈ S, dist x z < ε

public structure Shrinking (c : ℂ) : Prop where
  mem : c ∈ M
  local_pull : ∀ y : ℂ, ∃ δ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ S, IsPreconnected S →
      MapsTo (fun z ↦ point c z n) S (ball y δ) →
        ∀ x ∈ S, ∀ z ∈ S, dist x z < ε

public lemma finite_shrinking (h : ReturnJet.finiteCritical c) (e : c ∉ centers) : Shrinking c :=
  ⟨h.mem,shrinking_at h e⟩

public theorem Shrinking.compact (h : Shrinking c)
    (k : IsCompact K) : ∃ δ, 0 < δ ∧ SmallPreimages c K δ := by
  choose R p l using h.local_pull
  let W (y : ℂ) := ball y (R y)
  obtain ⟨t,v⟩ := k.elim_finite_subcover W (fun _ ↦ isOpen_ball)
    (fun y _ ↦ mem_iUnion.mpr ⟨y,mem_ball_self (p y)⟩)
  let D (y : ↥t) := W y
  have g : K ⊆ ⋃ y, D y := by
    intro x hx
    obtain ⟨y,m⟩ := mem_iUnion.mp (v hx)
    obtain ⟨b,d⟩ := mem_iUnion.mp m
    exact mem_iUnion.mpr ⟨⟨y,b⟩,d⟩
  obtain ⟨δ,a,u⟩ := lebesgue_number_lemma_of_metric k (fun _ ↦ isOpen_ball) g
  refine ⟨δ,a,fun ε b ↦ ?_⟩
  filter_upwards [(eventually_all_finset t).mpr (fun i _ ↦ l i ε b)] with n f y hy S o m
  obtain ⟨i,d⟩ := u y hy
  exact f i i.property S o (m.mono_right d)

public theorem compact_shrinking (h : ReturnJet.finiteCritical c) (e : c ∉ centers)
    (k : IsCompact K) : ∃ δ, 0 < δ ∧ SmallPreimages c K δ :=
  (finite_shrinking h e).compact k

public lemma SmallPreimages.pull (m : SmallPreimages c K δ) (p : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ y ∈ K, ∀ S, IsPreconnected S →
      MapsTo (fun z ↦ point c z n) S (ball y δ) → ∀ x ∈ S, ∀ z ∈ S, dist x z < ε :=
  ((eventually_gt_atTop 0).and (m ε p)).exists

end
end MandelbrotArea.Periods.Renorm.Julia
