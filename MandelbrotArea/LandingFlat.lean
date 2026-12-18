module

public import MandelbrotArea.LandingWindow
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
# An orbit whose reciprocal derivative vanishes to every order near zero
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

/-- A two-sided orbit in the postcritical set, with normalized reciprocal
derivative bounded by every power of the distance at the preceding mark. -/
public structure Flat (c : ℂ) where
  mark : ℤ → ℂ
  weight : ℤ → ℝ
  post : ∀ j, mark j ∈ Envelope.orbitSet c
  moves : ∀ j, mark (j+1) = quad c (mark j)
  step : ∀ j, weight j = 2 * ‖mark (j+1)‖ * weight (j+1)
  peak : weight 0 = 1
  interval : ∀ j, weight j ∈ Icc (0:ℝ) 1
  decay : ∀ p : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ j, r^p * weight j ≤ ‖mark j‖^p

namespace Minima.Window
variable (path : Window c)

public lemma step (j : ℤ) :
    path.weight j = 2 * ‖path.mark (j+1)‖ * path.weight (j+1) := by
  have t := path.tends (j+1)
  have a := (((tendsto_const_nhds (x := (2:ℝ))).mul t.fst_nhds.norm).mul path.tilt).mul
    t.snd_nhds
  rw [mul_one] at a
  refine tendsto_nhds_unique_of_eventuallyEq (path.tends j).snd_nhds a ?_
  filter_upwards [path.next j] with i b
  change wt c (path.scale i) (path.time i) (path.index i j) =
    2 * size c (path.index i (j+1)) * path.scale i *
      wt c (path.scale i) (path.time i) (path.index i (j+1))
  rw [b]
  exact (path.least i).step path.base _

public lemma decay (p : ℕ) (v : 0 < r) (d : Fast c r ((2*10^60)^p)) (j : ℤ) :
    r^p * path.weight j ≤ ‖path.mark j‖^p := by
  have t := path.tends j
  have x := (tendsto_const_nhds (x:=r^p)).mul t.snd_nhds
  have y := (t.fst_nhds.norm.pow p).add ((tendsto_const_nhds (x:=r^p)).mul path.drop)
  rw [mul_zero,add_zero] at y
  exact le_of_tendsto_of_tendsto x y (Eventually.of_forall fun i ↦
    (path.least i).decay path.base p v d (path.index i j))

end Minima.Window

public theorem flat (s : InfiniteReturns c) (d : ¬ ∃ B, 0 < B ∧ Supply c B) :
    Nonempty (Flat c) := by
  obtain ⟨seq⟩ := minima s d
  obtain ⟨path⟩ := seq.window
  refine ⟨path.mark,path.weight,(fun j ↦ (path.bounds j).1),path.moves,path.step,
    path.at_zero,(fun j ↦ (path.bounds j).2),fun p ↦ ?_⟩
  obtain ⟨r,v,f⟩ := fast_of_failure d (by positivity : (0:ℝ) < (2*10^60)^p)
  exact ⟨r,v,path.decay p v f⟩

end Landing

end
end MandelbrotArea.Periods.Ramified
