module

public import MandelbrotArea.SurgeryShiftBridgeCoherence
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
# From a shifted parameter contact to a dynamic corridor
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShiftBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

variable {m₀ : MeetingAt}

@[expose] public def values (m : MeetingAt) (M : ℝ) : Set ℂ :=
  {x | x = 0 ∨ ∃ Y F, Branch m M Y F ∧ F m.c = x}

public lemma chart (h : All m₀ M) :
    ChartLogs (m₀.Q m₀.c) (m₀.g m₀.c) (values m₀ M) (marks m₀.c m₀.n) := by
  intro y j
  obtain ⟨Y,b,rfl⟩ := Track.exists_track _ j
  obtain ⟨F,s⟩ := h Y b
  exact ⟨_,Or.inr ⟨_,_,s,rfl⟩,s.atPoint _ m₀.center⟩

public lemma coherent_anchor (a : All m₀ M) (b : 0 < T) (k : Anchored m₀ T) :
    Coherent (values m₀ M) M (mesh M m₀.H T) := by
  have m : 0 ≤ M := by
    obtain ⟨_,t⟩ := a id (Or.inl rfl)
    exact (norm_nonneg _).trans (t.bound _ m₀.center)
  have u : mesh M m₀.H T ≤ (fee M m₀.H + 1)*mesh M m₀.H T :=
    le_mul_of_one_le_left (mesh_pos m b _).le (by linarith only [fee_large (H:=m₀.H) m])
  refine ⟨Or.inl rfl,?_,?_⟩
  · rintro _ (rfl|⟨Y,F,s,rfl⟩)
    · simpa using m
    exact s.bound _ m₀.center
  rintro _ (rfl|⟨Y,F,s,rfl⟩) _ (rfl|⟨Z,G,t,rfl⟩) v
  · simp
  · rw [Complex.exp_zero,dist_comm] at v
    rw [dist_comm]
    linarith only [t.at_zero a b k (v.le.trans u)]
  · rw [Complex.exp_zero] at v
    linarith only [s.at_zero a b k (v.le.trans u)]
  exact s.match_logs t a b k v

public lemma coherent (a : All m₀ M) (b : 0 < T) (k : Displaced m₀ T) :
    Coherent (values m₀ M) M (mesh M m₀.H T) :=
  coherent_anchor a b k.anchored

public lemma Displaced.ne (k : Displaced m₀ T) : m₀.g m₀.c ≠ m₀.Q m₀.c := by
  intro h
  unfold Displaced at k
  rw [h,dist_self,mul_zero] at k
  exact (dist_pos.mpr (Track.ne (Y:=id) (Or.inl rfl : Track m₀ id)
    (m₀.core.inside m₀.center))).not_ge k

public theorem path (m : 0 ≤ M) (b : 0 < T) (H : ℝ) :
    ∃ K η : ℝ, 2 ≤ K ∧ 0 < η ∧ ∀ {p : MeetingAt}, p.H = H → All p M →
      Displaced p T → ∀ δ : ℝ, 0 < δ →
      Crossing (Tube (p.Q p.c) (marks p.c p.n) K η (dist (p.g p.c) (p.Q p.c)))
        (δ*dist (p.g p.c) (p.Q p.c)) (p.Q p.c) (p.g p.c) := by
  obtain ⟨K,η,k,e,g⟩ := Growth.path M (mesh_pos m b H)
  refine ⟨K,η,k,e,?_⟩
  rintro p rfl a u
  exact g u.ne (coherent a b u) (chart a)

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
