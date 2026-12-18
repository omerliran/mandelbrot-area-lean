module

public import MandelbrotArea.SurgeryOneBranchCentral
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
# An earliest marked period and one chosen branch of a complementary iterate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


public structure Phase (c : ℂ) (H : ↑components) (m : ℕ) (δ : ℝ) : Prop where
  short : m < period H
  nearest : Cluster.Nearest c (period H+m) H
  initial : Schottky.clear c ((1+δ)*dist c (central H).val) (period H-1)

@[expose] public def Pick (c : ℂ) (H : ↑components) (m : ℕ) (δ K : ℝ) (q : ℕ) :=
  ∃ i < m, ∃ g, Pull c ((1+δ)*dist c (central H).val) i g ∧
    dist (g c) c ≤ K*dist (critical (period H) c) c ∧
    Sites c ((1+δ)*dist c (central H).val) (period H) q g

public structure Stage (c : ℂ) (H : ↑components) (m : ℕ) (δ : ℝ) : Prop where
  short : m < period H
  first : Cluster.Nearest c (period H) H
  initial : Schottky.clear c ((1+δ)*dist c (central H).val) (period H-1)
  central_free : Schottky.clear c (dist c (central H).val/2) (period H+m)

public theorem Phase.stage (U₀ : Phase c H m δ) : Stage c H m δ := by
  refine ⟨U₀.short,⟨le_rfl,fun _ v ↦ U₀.nearest.2 _ (v.trans (Nat.le_add_right _ _))⟩,
    U₀.initial,?_⟩
  intro x h i b t
  obtain ⟨G,rfl,k⟩ := LocalSize.hit t
  rw [mem_ball,dist_comm] at h
  have j := U₀.nearest.2 G ((Nat.le_of_dvd (Nat.succ_pos _) k).trans b)
  linarith only [h,j,dist_nonneg (x:=c) (y:=(central H).val)]

namespace Stage
variable (U₀ : Stage c H m δ)
include U₀

public lemma gap (e : 0 < δ)
    (b : i < m) (g₀ : Pull c ((1+δ)*dist c (central H).val) i g)
    (v : x ∈ ball c (dist c (central H).val/2)) : critical (period H) x ≠ g x := by
  have z := ball_subset_ball (show dist c (central H).val/2 ≤ (1+δ)*dist c (central H).val by
    linarith only [mul_nonneg e.le (dist_nonneg (x:=c) (y:=(central H).val)),
      dist_nonneg (x:=c) (y:=(central H).val)]) v
  intro w
  apply U₀.central_free _ v _ (Nat.add_lt_add_left b (period H))
  rw [critical_eq,add_comm,iterate_add_apply,← critical_eq,w]
  exact g₀.ends _ z

public lemma nz (l : i < m) (h : Pull c ((1+δ)*dist c (central H).val) i g)
    (u : x ∈ ball c ((1+δ)*dist c (central H).val)) : g x - x ≠ 0 :=
  sub_ne_zero.mpr (h.ne U₀.initial (by have := U₀.short; omega) x u)

end Stage

end OneBranch

end
end MandelbrotArea.Periods.Surgery
