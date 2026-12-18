module

public import MandelbrotArea.SurgeryTwiceRatio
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
# Period and count conditions through twice the selected period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Twice

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks Windows Punctures.Contacts
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public structure Window (c : ℂ) (H : ↑components) (m : ℕ) (δ : ℝ) (q : ℕ) : Prop where
  outside : c ∉ attracting
  pos : 0 < δ
  small : δ ≤ 1
  short : m ≤ period H
  first : Cluster.Nearest c (period H) H
  initial : Schottky.clear c ((1+δ)*dist c (central H).val) (period H-1)
  core : Schottky.clear c (dist c (central H).val/2) (period H+m)
  counted : ∃ I : Finset ↑components, I.card ≤ q ∧
    Covers c (period H+m) ((1+δ)*dist c (central H).val) I

namespace Window
variable (h₀ : Window c H m δ q)
include h₀

public theorem stage : Stage c H (m-1) δ := by
  refine ⟨by have := period_pos H;have := h₀.short;omega,h₀.first,h₀.initial,?_⟩
  exact fun x l j t ↦ h₀.core x l j (by omega)

public theorem few : Blocks.Few c H (m-1) δ (q+1) := by
  obtain ⟨I,l,g⟩ := h₀.counted
  exact ⟨I.image period,Finset.card_image_le.trans_lt (Nat.lt_succ_of_le l),
    fun F _ v a ↦ Finset.mem_image_of_mem _ (g F (by omega) a)⟩

public theorem shield :
    Shield c H (m/(2*(q+1))) (Younger.scale (4/δ+2)*Blocks.growth (q+1)) := by
  have u := h₀.few.shield h₀.outside h₀.pos h₀.small h₀.stage (Nat.succ_pos _)
  rintro z ⟨i,l,b⟩
  rw [← Nat.div_div_eq_div_mul] at l
  exact u z ⟨i,l.trans_le (Nat.div_le_div_right (by omega : m/2 ≤ m-1)),b⟩

public theorem bunch : Bunch c H (δ/4) q := by
  have y := center_dist_pos h₀.outside H
  have w : Cloud c H 0 δ 0 :=
    ⟨period_pos H,h₀.first,h₀.initial,fun _ l ↦ (Nat.not_lt_zero _ l).elim⟩
  apply w.bunch h₀.outside h₀.pos
  obtain ⟨I,l,u⟩ := h₀.counted
  refine (Finset.card_le_card (show _ ⊆ I from ?_)).trans l
  intro G e
  obtain ⟨f,t⟩ := Circuit.mem_near.mp e
  exact u G (by omega) (t.trans_lt (mul_lt_mul_of_pos_right (by linarith only [h₀.pos]) y))

end Window

end Twice

end
end MandelbrotArea.Periods.Surgery
