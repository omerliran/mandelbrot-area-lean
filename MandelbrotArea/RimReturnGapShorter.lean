module

public import MandelbrotArea.RimReturnGapDescent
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
# A strictly shorter guided return from any small derivative near the protected scale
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

public lemma low_room (Y : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c)
    (l : m ≤ n) (h : ‖dyn c n‖ ≤ 2*‖dyn c m‖) (p : 0 < η) (a : 32768*η ≤ 1) :
    Backward.Inverse c (critical m c) c m (4096*η*d) := by
  have D := Y.pos
  apply prefix_inverse Y z l (by positivity)
  have U : d ≤ 2*‖dyn c m‖*‖deriv f 0‖ :=
    (chart_size Y z).ge.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left U p.le,
    mul_le_mul_of_nonneg_right a (mul_nonneg (norm_nonneg (dyn c m))
      (norm_nonneg (deriv f 0)))]

public theorem StableDrop.guided (h : StableDrop c n m) (s : NoShort c n)
    (b : 16*‖dyn c n‖ ≤ 1) (v : dist (critical n c) c ≤ T*L^2)
    (z₀ : 0 < L) (A₀ : ∀ j < n, L ≤ ‖critical j c‖)
    (t : 0 < η) (a : 32768*η ≤ 1) (r : 1024*η*T ≤ 1) :
    ∃ K ≤ L, Guided c n (n-m-1) K η := by
  obtain ⟨R,f,g,v₀,Q,w,j,e,Y,z⟩ := h.marks
  have l := h.short
  obtain ⟨G,H,q⟩ := low_room Y z l.le h.gain t a
  obtain ⟨K,o,V,W⟩ := crossing_scale H q
  have D := norm_pos_iff.mpr (s.weaken l.le).nonzero
  have M₀ : K^2 ≤ 128*η*‖deriv f 0‖ := by
    apply le_of_mul_le_mul_left _ D
    linarith only [W,congrArg (fun x : ℝ ↦ η*x) (chart_size Y z),
      mul_le_mul_of_nonneg_right h.gain
        (show 0 ≤ η*‖deriv f 0‖ by positivity)]
  have B : K ≤ L := by
    apply le_of_sq_le_sq _ z₀.le
    linarith only [M₀,mul_le_mul_of_nonneg_left (short_radius s b Y z) t.le,
      mul_le_mul_of_nonneg_left v t.le,mul_le_mul_of_nonneg_right r (sq_nonneg L)]
  have J : η < 1 := by linarith only [a]
  obtain ⟨u,M,F,x,X,T₀,P⟩ := slide t J l Y z Q w j e rfl H q
  have Z : n-m-1+1=n-m := by omega
  have S := cross_slope s l.le Y z H q M F X T₀ P h.cap
  rw [← Z,iterate_succ_apply'] at P
  refine ⟨K,B,by omega,o,t,J,fun i p ↦ B.trans (A₀ i (by omega)),by rwa [Z],
    _,f,Y,z,?_,?_,u,M,F,(crossing_size H q o V T₀ P).2⟩
  · linarith only [M₀,mul_le_mul_of_nonneg_right a (norm_nonneg (deriv f 0)),
      norm_nonneg (deriv f 0)]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr s.nonzero)
  have E := congrArg (fun x : ℝ ↦ η*x) (chart_size Y z)
  linarith only [E,W,mul_le_mul_of_nonneg_right h.cap (sq_nonneg K)]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
