module

public import MandelbrotArea.RimReturnGapLocalRecord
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
# A central disk at records tested near a single orbit point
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

public theorem Pinned.zero (h : Pinned c n A C) (p : 68 ≤ C)
    (s : NoShort c n) (a : 1 ≤ A) (t : 0 < η) (r : η < 1)
    (J : 16384*η*A ≤ 1) (K : 8192*A*(64*η*A) ≤ 1)
    (l : m < n) (j : d = R*‖v‖)
    (Y : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c)
    (Q : Expansion.Pullback c (critical n c) m R g) (w : g 0 = critical (n-m) c)
    (v₀ : v ∈ disk) (e : g v = c) :
    ∃ x, (quad c)^[n-m-1] x = 0 ∧ dist x c ≤ (9*(1/η^3)+16)*‖deriv f 0‖ := by
  have u := (stop_distance Q v₀ e).trans j.symm
  have b := h.chart p Y z l.le (by linarith only [u,Y.pos])
  have N : ‖dyn c m‖ ≤ 8*‖dyn c n‖ := by
    have W := slope_compare s ⟨f,Y,z⟩ l one_pos le_rfl (by rw [u];simp)
    norm_num at W
    exact W
  have D := Y.pos
  have I : Backward.Inverse c (critical m c) c m (4096*η*d) := by
    apply prefix_inverse Y z l.le (by positivity)
    have V : d ≤ A*‖dyn c m‖*‖deriv f 0‖ :=
      (chart_size Y z).ge.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left V t.le,mul_le_mul_of_nonneg_right J
      (mul_nonneg (norm_nonneg (dyn c m)) (norm_nonneg (deriv f 0)))]
  obtain ⟨G,H,q⟩ := I
  obtain ⟨L,o,V,W⟩ := crossing_scale H q
  have B : 8192*A*L^2 ≤ ‖deriv f 0‖ := by
    have M := chart_size Y z
    have D' := pos_of_mul_pos_left (Y.pos.trans_eq M.symm) (norm_nonneg _)
    have S : L^2 ≤ 64*η*A*‖deriv f 0‖ := by
      apply le_of_mul_le_mul_left _ D'
      linarith only [congrArg (fun x : ℝ ↦ A*x) W,congrArg (fun x : ℝ ↦ (64*η*A)*x) M,
        mul_le_mul_of_nonneg_right b (sq_nonneg L)]
    linarith only [mul_le_mul_of_nonneg_left S (zero_le_one.trans a),
      mul_le_mul_of_nonneg_right K (norm_nonneg (deriv f 0))]
  have X (i : ℕ) (y : i < n-m-1) : L ≤ ‖critical i c‖ := by
    have H₀ := h.width p a Y z (i:=m) (j:=i) (by omega) u N
    exact le_of_sq_le_sq (le_of_mul_le_mul_left (B.trans H₀)
      (by have := one_pos.trans_le a; positivity)) (norm_nonneg _)
  obtain ⟨x,U,E,_⟩ := nearby_clear s t r l o j Y z Q w v₀ e H q X V W b
    (K:=1) (by rw [mul_one];exact N)
  exact ⟨x,U,E.trans (mul_le_mul_of_nonneg_left (by
    linarith only [B,mul_le_mul_of_nonneg_right a (sq_nonneg L),sq_nonneg L]) (by positivity))⟩

end Local

end Gap

namespace Gap.Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

public theorem clear_pin (k : 1 ≤ K) (p : 1 ≤ A) :
    ∃ ι : ℝ, 0 < ι ∧ ι ≤ 1 ∧ ∀ {c : ℂ} {n : ℕ} {d : ℝ}, NoShort c (n+1) →
      Pinned c (n+1) A 68 → 0 < d → (∀ y ∈ zeros c n, d ≤ K*dist y c) →
        ClearDisk c n (ι*d) := by
  obtain ⟨η,t,u,a,b⟩ := Gap.fraction p
  let C := 9*(1/η^3)+16
  have l := one_pos.trans_le k
  have y : 0 < C := by unfold C;positivity
  let ι := min 1 (1/(4*K*C))
  have e : 0 < ι := lt_min one_pos (by positivity)
  refine ⟨ι,e,min_le_left _ _,?_⟩
  intro c n d s h o v
  let R := 4*‖c‖*‖dyn c (n+1)‖+1
  have p₀ : 0 < R := by unfold R; positivity
  have F : ¬ Backward.Inverse c (critical (n+1) c) c (n+1) R := by
    intro Q
    have Z : 4*‖c‖*‖dyn c (n+1)‖+1 ≤ 4*‖c‖*‖dyn c (n+1)‖ :=
      Q.slope (Nat.succ_pos _)
    linarith only [Z]
  obtain ⟨m,L,D,f,g,i,_,Q,w,q,E,Y,z⟩ := obstruction s p₀ F
  obtain ⟨x,U,V⟩ := h.zero le_rfl s p t u a b L rfl Y z Q w q E
  have J := (v x ⟨_,by omega,U⟩).trans (mul_le_mul_of_nonneg_left V l.le)
  change d ≤ K*(C*‖deriv f 0‖) at J
  apply clear_at_inverse (mul_pos e o) (B:=‖deriv f 0‖)
  · have M : ι*(4*K*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_left J e.le,
      mul_le_mul_of_nonneg_right M (norm_nonneg (deriv f 0))]
  rw [chart_size Y z]
  exact ⟨_,Y,z⟩

end Gap.Local

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
