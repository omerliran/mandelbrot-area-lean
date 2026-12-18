module

public import MandelbrotArea.RimReturnGapCopy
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
# Every actual obstruction at a derivative record gives a comparable landing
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

public lemma fraction (p : 1 ≤ A) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 16384*η*A ≤ 1 ∧ 8192*A*(64*η*A) ≤ 1 := by
  have q := one_pos.trans_le p
  refine ⟨1/(1048576*A^2),by positivity,?_,?_,?_⟩
  · rw [div_lt_one (by positivity)]
    linarith only [one_le_pow₀ p (n:=2)]
  · field_simp
    linarith only [p]
  field_simp
  norm_num

public lemma room (Y : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c)
    (h : Low c A n) (l : m ≤ n) (p : 0 < η) (a : 16384*η*A ≤ 1) :
    Backward.Inverse c (critical m c) c m (4096*η*d) := by
  have k := chart_size Y z
  have D := Y.pos
  apply prefix_inverse Y z l (by positivity)
  have U : d ≤ A*‖dyn c m‖*‖deriv f 0‖ :=
    k.ge.trans (mul_le_mul_of_nonneg_right (h m l) (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left U p.le,
    mul_le_mul_of_nonneg_right a (mul_nonneg (norm_nonneg (dyn c m))
      (norm_nonneg (deriv f 0)))]

public lemma small_scale (Y : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c)
    (h : Low c A n) (l : m ≤ n) (p : 1 ≤ A) (a : 8192*A*(64*η*A) ≤ 1)
    (q : ‖dyn c m‖*(64*L^2) = 4096*η*d) :
    8192*A*L^2 ≤ ‖deriv f 0‖ := by
  have k := chart_size Y z
  have D := pos_of_mul_pos_left (Y.pos.trans_eq k.symm) (norm_nonneg _)
  have b : L^2 ≤ 64*η*A*‖deriv f 0‖ := by
    apply le_of_mul_le_mul_left _ D
    have E := congrArg (fun x : ℝ ↦ A*x) q
    have F := congrArg (fun x : ℝ ↦ (64*η*A)*x) k
    linarith only [E,F,mul_le_mul_of_nonneg_right (h m l) (sq_nonneg L)]
  linarith only [mul_le_mul_of_nonneg_left b (zero_le_one.trans p),
    mul_le_mul_of_nonneg_right a (norm_nonneg (deriv f 0))]

/-- The obstruction radius need not be comparable to the nearest
earlier distance. Its own pullback supplies the central chart
and the complementary clearance. -/
public theorem fold (s : NoShort c n) (h : Low c A n)
    (p : 1 ≤ A) (t : 0 < η) (u : η < 1)
    (a : 16384*η*A ≤ 1) (b : 8192*A*(64*η*A) ≤ 1)
    (l : m < n) (j : d = R*‖v‖)
    (Y : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c)
    (Q : Expansion.Pullback c (critical n c) m R g) (w : g 0 = critical (n-m) c)
    (v₀ : v ∈ disk) (e : g v = c) :
    ∃ L : ℝ, 0 < L ∧ L^2 ≤ ‖deriv f 0‖ ∧
      Nearby c (n-m-1) L (9*(1/η^3)+16) (16*(1024*A/η)) (9*stretch (1-η)) := by
  have U := (stop_distance Q v₀ e).trans j.symm
  have N : ‖dyn c m‖ ≤ 8*‖dyn c n‖ := by
    have W := slope_compare s ⟨f,Y,z⟩ l one_pos le_rfl (by rw [U];simp)
    norm_num at W
    exact W
  obtain ⟨G,H,q⟩ := room Y z h l.le t a
  obtain ⟨L,r,V,W⟩ := crossing_scale H q
  have F := small_scale Y z h l.le p b W
  have J (i : ℕ) (k : i < n-m-1) : L ≤ ‖critical i c‖ := by
    have K := copy_clear Y z p h (i:=m) (j:=i) (by omega) N
    exact le_of_sq_le_sq (le_of_mul_le_mul_left (F.trans K)
      (by have := one_pos.trans_le p; positivity)) (norm_nonneg _)
  refine ⟨L,r,?_,nearby_clear s t u l r j Y z Q w v₀ e H q J V W (h m l.le)
    (by rw [mul_one];exact N)⟩
  linarith only [F,mul_le_mul_of_nonneg_right p (sq_nonneg L),sq_nonneg L]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
