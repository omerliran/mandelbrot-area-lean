module

public import MandelbrotArea.SurgeryShiftBridgeLog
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
# A shifted contact and the moving earlier roots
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

public structure MeetingAt where
  c : ℂ
  R : ℝ
  r : ℝ
  D : ℝ
  H : ℝ
  n : ℕ
  a : ℂ
  g : ℂ → ℂ
  Q : ℂ → ℂ
  pos : 0 < r
  core : Punctures.Core c R r D H
  free : Schottky.clear c R n
  loc : a ∈ closedBall c r
  target : g a = Q a
  ana : AnalyticOnNhd ℂ Q (ball c R)
  last : AnalyticOnNhd ℂ g (ball c R)
  protectedQ : ∀ z ∈ ball c R, Q z ∉ marks z n
  protectedG : ∀ z ∈ ball c R, g z ∉ marks z n

variable {m₀ : MeetingAt}

public lemma MeetingAt.center (m₀ : MeetingAt) : m₀.c ∈ closedBall m₀.c m₀.r :=
  mem_closedBall_self m₀.pos.le

@[expose] public def Track (m : MeetingAt) (Y : ℂ → ℂ) :=
  Y = id ∨ ∃ i < m.n, Pull m.c m.R i Y

namespace Track

public lemma mem (u : Track m₀ Y) (p : z ∈ ball m₀.c m₀.R) : Y z ∈ marks z m₀.n := by
  rcases u with rfl|⟨i,k,b⟩
  · exact mem_insert _ _
  exact mem_insert_of_mem _ (show Earlier z m₀.n (Y z) from ⟨i,k,b.ends _ p⟩)

public lemma ne (u : Track m₀ Y) (p : z ∈ ball m₀.c m₀.R) : Y z ≠ m₀.Q z :=
  fun h ↦ m₀.protectedQ z p (h ▸ u.mem p)

public lemma other (u : Track m₀ Y) (p : z ∈ ball m₀.c m₀.R) : Y z ≠ m₀.g z :=
  fun h ↦ m₀.protectedG z p (h ▸ u.mem p)

public lemma ana (u : Track m₀ Y) : AnalyticOnNhd ℂ Y (ball m₀.c m₀.R) := by
  rcases u with rfl|⟨i,k,b⟩
  · exact analyticOnNhd_id
  exact b.ana

public lemma sep (u : Track m₀ Y) (v : Track m₀ Z)
    (p : z ∈ ball m₀.c m₀.R) (q : x ∈ ball m₀.c m₀.R) (e : Y x ≠ Z x) : Y z ≠ Z z := by
  rcases u with rfl|⟨i,k,b⟩ <;> rcases v with rfl|⟨j,l,d⟩
  · exact (e rfl).elim
  · exact (d.ne m₀.free l _ p).symm
  · exact b.ne m₀.free k _ p
  exact fun a ↦ e ((agreement m₀.free p k.le l.le b d a).2 q)

public lemma exists_track (m₀ : MeetingAt) (u : y ∈ marks m₀.c m₀.n) :
    ∃ Y, Track m₀ Y ∧ Y m₀.c = y := by
  rcases u with rfl|⟨i,l,e⟩
  · exact ⟨id,Or.inl rfl,rfl⟩
  obtain ⟨Y,h,rfl⟩ := Punctures.extend m₀.free (m₀.core.inside m₀.center) l.le e
  exact ⟨Y,Or.inr ⟨i,l,h⟩,rfl⟩

end Track

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
