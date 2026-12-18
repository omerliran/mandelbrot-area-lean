module

public import MandelbrotArea.LandingWeights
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
# A sequence of minima with the weights tending to one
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

public structure Minima (c : ℂ) where
  scale : ℕ → ℝ
  time : ℕ → ℕ
  base : InfiniteReturns c
  least : ∀ i, Minimum c (scale i) (time i)
  tilt : Tendsto scale atTop (𝓝 1)
  drop : Tendsto (fun i ↦ cost c (scale i) (time i)) atTop (𝓝 0)

public lemma minima (s : InfiniteReturns c) (d : ¬ ∃ B, 0 < B ∧ Supply c B) :
    Nonempty (Minima c) := by
  choose u m a b t using fun i : ℕ ↦ minimum s d
    (by positivity : (0:ℝ) < 1/((i:ℝ)+1))
  refine ⟨u,m,s,a,?_,?_⟩
  · have g := (tendsto_const_nhds (x:=(1:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at g
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
      (fun i ↦ (a i).tilt.le) (fun i ↦ (b i).le)
  · exact squeeze_zero (fun i ↦ (cost_pos s (a i).tilt.le _).le)
      (fun i ↦ (t i).le) tendsto_one_div_add_atTop_nhds_zero_nat

namespace Minima
variable (m : Minima c)

public lemma later : Tendsto m.time atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro n
  obtain ⟨κ,t,_,b⟩ := cut m.base n one_pos
  filter_upwards [m.drop.eventually_lt_const t] with i h
  exact b _ ((cost_base (m.least i).tilt.le _).trans_lt h)

@[expose] public def index (i : ℕ) (j : ℤ) := ((m.time i:ℤ)+j).toNat

public lemma late (j : ℤ) : Tendsto (fun i ↦ m.index i j) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro n
  filter_upwards [m.later.eventually (eventually_ge_atTop (n+j.natAbs))] with i h
  unfold index
  omega

public lemma next (j : ℤ) : ∀ᶠ i in atTop, m.index i (j+1) = m.index i j + 1 := by
  filter_upwards [m.later.eventually (eventually_ge_atTop j.natAbs)] with i h
  unfold index
  omega

@[expose] public def cell (i : ℕ) (j : ℤ) : ℂ × ℝ :=
  ((quad c)^[m.index i j] 0, wt c (m.scale i) (m.time i) (m.index i j))

public lemma inside (i : ℕ) (j : ℤ) : m.cell i j ∈
    closedBall (0:ℂ) 2 ×ˢ Icc (0:ℝ) 1 := by
  refine ⟨mem_closedBall_zero_iff.mpr ?_, (m.least i).interval m.base _⟩
  change size c (m.index i j) ≤ 2
  cases m.index i j with
  | zero => norm_num [size]
  | succ k => rw [size,zero_start];exact critical_bound m.base.exceptional_mem.1 k

end Minima

end Landing

end
end MandelbrotArea.Periods.Ramified
