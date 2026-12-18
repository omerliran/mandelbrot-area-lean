module

public import MandelbrotArea.SurgeryBlocksBounded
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
# Selecting a gain from finitely many nearby periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Windows

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks Punctures.Contacts
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

@[expose] public def PeriodsIn (c : ℂ) (n : ℕ) (R : ℝ) (I : Finset ℕ) :=
  ∀ G : ↑components, period G ≤ n → dist c (central G).val < R → period G ∈ I

public lemma gain (p : 0 < δ) (q : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (1+η)^(q+1) ≤ 1+δ := by
  have y : ContinuousAt (fun x : ℝ ↦ (1+x)^(q+1)) 0 :=
    (continuousAt_const.add continuousAt_id).pow _
  have e := y.continuousWithinAt (s:=Ioi 0)
  have l : (1+(0:ℝ))^(q+1) < 1+δ := by simpa using p
  obtain ⟨z,t,v⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (show (0:ℝ)<1 from one_pos))).and
      (e.eventually (gt_mem_nhds l))).exists
  exact ⟨z,t.1,t.2.le,le_of_lt v⟩

public lemma previous
    (t : ¬Schottky.clear c ((1+η)*dist c (central H).val) (period H-1)) :
    ∃ G : ↑components, Cluster.Nearest c (period G) G ∧ period G < period H ∧
      dist c (central G).val < (1+η)*dist c (central H).val := by
  unfold Schottky.clear at t
  push Not at t
  obtain ⟨x,a,i,u,b⟩ := t
  obtain ⟨G,rfl,h⟩ := LocalSize.hit b
  have y := closest_spec c i
  have z := y.2 G (Nat.le_of_dvd (Nat.succ_pos i) h)
  rw [mem_ball,dist_comm] at a
  exact ⟨closest c i,⟨le_rfl,fun K g ↦ y.2 K (g.trans y.1)⟩,
    y.1.trans_lt (by omega),z.trans_lt a⟩

end Windows

end
end MandelbrotArea.Periods.Surgery
