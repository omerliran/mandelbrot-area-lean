module

public import MandelbrotArea.RecoverBuild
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Area, radial sum and coverage directly from the algebraic interpolation table
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

open MeasureTheory

@[expose] public def table (n : ℕ) : ℂ → ℂ := build n n

public theorem table_agree (N : ℕ) : Agree table residue N :=
  fun a k p _ ↦ build_agree _ a k p le_rfl

public lemma table_mass (a : ↑centers) (k : ℕ) :
    ‖table (duration a*k) a.val‖^2 / (((duration a*k:ℕ):ℝ) * duration a) =
      mass (duration a*k) a.val := by
  cases k with
  | zero => simp [mass]
  | succ k => rw [mass,table_agree _ _ _ (Nat.succ_pos k) le_rfl]

public theorem coverage :
    Ample c ↔ ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∃ s : Finset ↑centers, s.card = N ∧
      ∀ a ∈ s, ∃ m, (dist c a.val)^2 ≤ K*N*
        ∑ k ∈ Finset.range m, ‖table (duration a*k) a.val‖^2 /
          (((duration a*k:ℕ):ℝ) * duration a) := by
  simp only [coverage_iff,condition,partialMass,table_mass]

public theorem rows : inside table = row := by
  funext n
  rw [(table_agree n).interior le_rfl,inside_eq]

public theorem weights : outer table = weight := by
  funext n
  rw [← outer_eq,outer,outer,(table_agree (depth n)).exterior]

public theorem area_M : volume.real M = π * (1 - ∑' n, outer table n) := by
  rw [weights,area,show outer residue = weight from funext outer_eq]

public theorem radial_sum :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -2*(π:ℂ)*(∑' n, inside table n : ℝ) := by
  rw [rows,unweighted]

public theorem area_H : HasSum (inside table) (volume.real attracting / π) := by
  rw [rows]; exact row_total

public theorem endpoint :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (π * ∑' n, inside table n)) := by
  rw [rows]; exact lambert

public theorem area_E :
    HasSum (fun n ↦ outer table n + inside table n) (1 - volume.real exceptional/π) := by
  rw [weights,rows,← show outer residue = weight from funext outer_eq]
  exact total

public theorem finite_limit :
    Tendsto (fun n ↦ budget (build n) n) atTop (𝓝 (1 - volume.real exceptional/π)) := by
  apply limit.congr'
  exact Eventually.of_forall fun n ↦ (budget_eq (self_agree n)).trans (budget_eq (build_agree n)).symm

public theorem full :
    volume exceptional = 0 ↔ Tendsto (fun n ↦ budget (build n) n) atTop (𝓝 1) := by
  rw [full_iff,total.tsum_eq]
  exact ⟨fun h ↦ h ▸ finite_limit,fun h ↦ tendsto_nhds_unique finite_limit h⟩

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
