module

public import MandelbrotArea.RimReturnGapLocalFloor
import Ray.Analytic.Log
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
# Uniform constants for points in the thick path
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
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

variable {J : ℝ}

public theorem tube_test (k : 1 ≤ K) (e : 0 < η) (a : η ≤ 1)
    (o : 0 < ι) (q : ι ≤ 1) (p : 1 ≤ A) (j : 1 ≤ J) :
    ∃ T : ℝ, Real.exp 10 ≤ T ∧
      ∀ {c z : ℂ} {n : ℕ} {d B C : ℝ}, T ≤ B → J * reachFactor B K η ι ≤ C →
        NoShort c (n+1) → 0 < d → ClearDisk c n (ι*d) →
        (∀ y ∈ zeros c n, d ≤ J*dist y c) → Pinned c (n+1) A C →
        z ∈ Tube c {y | Preimages.Earlier c n y} K η d →
        Test (Growth.deviation c n) z (η*d) (d*‖dyn c n‖) T B := by
  have h := a.trans k
  have l := one_pos.trans_le k
  let σ := min 1 (Growth.cut K η ι/(2*K))
  have v : 0 < σ := lt_min one_pos (div_pos (cut_pos e h o) (by positivity))
  have y : 2*σ*K ≤ Growth.cut K η ι := by
    rw [mul_assoc,mul_left_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let F := 64*A*(1+8*K)/(σ*(ι/4))
  let T := max (Real.exp 10) (max 1 F / η)
  have M : max 1 F ≤ T*η := (div_le_iff₀ e).mp (le_max_right _ _)
  have E : Real.exp 10 ≤ T := le_max_left _ _
  refine ⟨T,E,?_⟩
  intro c z n d B C W D s t b r g u U
  obtain ⟨m,i,X,Y⟩ := precise s e h k t o b u v (min_le_left _ _) y
  have H := norm_pos_iff.mpr (s.weaken (Nat.le_succ n)).nonzero
  have L : 0 < ‖critical n c‖ := by
    rw [critical_eq]
    exact norm_pos_iff.mpr (b.avoids n le_rfl _ (mem_ball_self b.pos))
  have V : ‖(quad c)^[n] z‖ ≤ ‖critical n c‖ + ‖Growth.deviation c n z‖ :=
    sub_le_iff_le_add'.mp (norm_sub_norm_le _ _)
  have P : ι * (d*‖dyn c n‖) ≤ 4*‖critical n c‖ := by
    linarith only [b.slope le_rfl]
  have Z := g.reach ((large_one E).trans W) k o e t j r D U Y P i
  have f := translate_arith (β:=ι/4) L (mul_nonneg t.le (norm_nonneg _))
    (norm_nonneg _) (mul_pos t H) k p (by positivity) (by linarith only [q])
    (by linarith only [P]) V v (direct_product Z p v t X Y)
    ((le_max_left _ _).trans M)
    ((div_le_iff₀' (by positivity)).mp ((le_max_right _ F).trans M))
  rw [Floor,slope_eq]
  exact f.trans_eq (by ring)

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
