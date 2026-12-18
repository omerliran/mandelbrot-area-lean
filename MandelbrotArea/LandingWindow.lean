module

public import MandelbrotArea.LandingSequence
public import MandelbrotArea.PostcriticalPartition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Simultaneous compactness for all time offsets
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}

open Renorm.Envelope

namespace Minima
variable (seq : Minima c)

public def select {σ : ℕ → ℕ} (a : StrictMono σ) : Minima c where
  scale := seq.scale ∘ σ
  time := seq.time ∘ σ
  base := seq.base
  least i := seq.least (σ i)
  tilt := seq.tilt.comp a.tendsto_atTop
  drop := seq.drop.comp a.tendsto_atTop

public structure Window (c : ℂ) extends Minima c where
  trace : ℤ → ℂ × ℝ
  tends : ∀ j, Tendsto (fun i ↦ toMinima.cell i j) atTop (𝓝 (trace j))
  bounds : ∀ j, (trace j).1 ∈ orbitSet c ∧ (trace j).2 ∈ Icc (0:ℝ) 1

include seq in
public lemma window : Nonempty (Window c) := by
  let S : Set (ℤ → ℂ × ℝ) :=
    {w | ∀ j, w j ∈ (orbitSet c) ×ˢ Icc (0:ℝ) 1}
  have k : IsCompact S := isCompact_pi_infinite fun _ ↦
    (orbitSet_compact seq.base).prod isCompact_Icc
  have b (i : ℕ) : seq.cell i ∈ S :=
    fun j ↦ ⟨subset_closure ⟨seq.index i j,rfl⟩,(seq.inside _ _).2⟩
  obtain ⟨w,p,σ,a,t⟩ := k.tendsto_subseq b
  exact ⟨seq.select a,w,tendsto_pi_nhds.mp t,p⟩

namespace Window
variable (w : Window c)

@[expose] public def mark (j : ℤ) := (w.trace j).1
@[expose] public def weight (j : ℤ) := (w.trace j).2

public lemma at_zero : w.weight 0 = 1 := by
  refine tendsto_nhds_unique_of_eventuallyEq (w.tends 0).snd_nhds tendsto_const_nhds ?_
  filter_upwards with i
  change wt c (w.scale i) (w.time i) (w.index i 0) = 1
  rw [show w.index i 0 = w.time i by simp [index]]
  exact (w.least i).peak w.base

public lemma moves (j : ℤ) : w.mark (j+1) = quad c (w.mark j) := by
  have t := (w.tends j).fst_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (w.tends (j+1)).fst_nhds
    ((t.pow 2).add tendsto_const_nhds) ?_
  filter_upwards [w.next j] with i h
  change (quad c)^[w.index i (j+1)] 0 = quad c ((quad c)^[w.index i j] 0)
  rw [h,iterate_succ_apply']

end Window
end Minima

end Landing

end
end MandelbrotArea.Periods.Ramified
