module

public import MandelbrotArea.RescaleLocalRecord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# A guided return inside a record restricted to the central disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contraction.Carve
variable {η ι σ α β γ D H M : ℝ}

open Ramified.Landing.FullPull
open Gap
open MandelbrotArea.Univalent

/-- The only uses of a global record in the construction of a guided
return are at the obstruction and at the copied prefix. -/
public theorem NearbyLow.guide (h : NearbyLow c A n) (s : NoShort c n)
    (p : 1 ≤ A) (t : 0 < η) (r : η < 1)
    (a : 16384*η*A ≤ 1) (b : 8192*A*(64*η*A) ≤ 1)
    (l : m < n) (j : d = R*‖v‖)
    (Y : Pullback c (critical n c) n d f) (z : f 0 = c)
    (Q : Pullback c (critical n c) m R g) (w : g 0 = critical (n-m) c)
    (v₀ : v ∈ disk) (e : g v = c) :
    ∃ B : ℝ, Guided c n (n-m-1) B η := by
  have U := (stop_distance Q v₀ e).trans j.symm
  have H := h.block Y z l U
  have N : ‖dyn c m‖ ≤ 8*‖dyn c n‖ := by
    have W := slope_compare s ⟨f,Y,z⟩ l one_pos le_rfl (by rw [U];simp)
    norm_num at W
    exact W
  have D := Y.pos
  have I : Backward.Inverse c (critical m c) c m (4096*η*d) := by
    apply prefix_inverse Y z l.le (by positivity)
    have V : d ≤ A*‖dyn c m‖*‖deriv f 0‖ :=
      (chart_size Y z).ge.trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left V t.le,
      mul_le_mul_of_nonneg_right a (mul_nonneg (norm_nonneg (dyn c m))
        (norm_nonneg (deriv f 0)))]
  obtain ⟨G,P,q⟩ := I
  obtain ⟨B,o,V,W⟩ := crossing_scale P q
  have J : 8192*A*B^2 ≤ ‖deriv f 0‖ := by
    have M := chart_size Y z
    have D' := pos_of_mul_pos_left (Y.pos.trans_eq M.symm) (norm_nonneg _)
    have S : B^2 ≤ 64*η*A*‖deriv f 0‖ := by
      apply le_of_mul_le_mul_left _ D'
      linarith only [congrArg (fun x : ℝ ↦ A*x) W,congrArg (fun x : ℝ ↦ (64*η*A)*x) M,
        mul_le_mul_of_nonneg_right H (sq_nonneg B)]
    linarith only [mul_le_mul_of_nonneg_left S (zero_le_one.trans p),
      mul_le_mul_of_nonneg_right b (norm_nonneg (deriv f 0))]
  obtain ⟨u,M,F,x,X,T,Z⟩ := slide t r l Y z Q w v₀ e j P q
  have K : n-m-1+1=n-m := by omega
  have S := cross_slope s l.le Y z P q M F X T Z N
  rw [← K,iterate_succ_apply'] at Z
  refine ⟨B,by omega,o,t,r,?_,by rwa [K],d,f,Y,z,?_,?_,u,M,F,
    (crossing_size P q o V T Z).2⟩
  · intro i k
    have A₀ := local_clear Y z p h (i:=m) (j:=i) (by omega) U N
    exact le_of_sq_le_sq (le_of_mul_le_mul_left (J.trans A₀)
      (by have := one_pos.trans_le p; positivity)) (norm_nonneg _)
  · linarith only [J,mul_le_mul_of_nonneg_right p (sq_nonneg B),sq_nonneg B]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr s.nonzero)
  linarith only [congrArg (fun x : ℝ ↦ η*x) (chart_size Y z),
    W,mul_le_mul_of_nonneg_right N (sq_nonneg B)]

public theorem NearbyLow.guided (h : NearbyLow c A n) (s : NoShort c n)
    (i : 0 < n) (p : 1 ≤ A) (t : 0 < η) (r : η < 1)
    (a : 16384*η*A ≤ 1) (b : 8192*A*(64*η*A) ≤ 1) :
    ∃ k B, Guided c n k B η := by
  let R := 4*‖c‖*‖dyn c n‖+1
  have p₀ : 0 < R := by unfold R; positivity
  have F : ¬ Backward.Inverse c (critical n c) c n R := by
    intro Q
    have Z : 4*‖c‖*‖dyn c n‖+1 ≤ 4*‖c‖*‖dyn c n‖ := Q.slope i
    linarith only [Z]
  obtain ⟨m,l,D,f,g,v,_,Q,w,q,e,Y,z⟩ := obstruction s p₀ F
  exact ⟨_,h.guide s p t r a b l rfl Y z Q w q e⟩

public theorem clear_nearby (k : 1 ≤ K) (p : 1 ≤ A) :
    ∃ ι : ℝ, 0 < ι ∧ ι ≤ 1 ∧ ∀ {c : ℂ} {n : ℕ} {d : ℝ}, NoShort c (n+1) →
      NearbyLow c A (n+1) → 0 < d → (∀ y ∈ zeros c n, d ≤ K*dist y c) →
        ClearDisk c n (ι*d) := by
  obtain ⟨η,t,u,a,b⟩ := Gap.fraction p
  let C := 9*(1/η^3)+16
  have l := one_pos.trans_le k
  have y : 0 < C := by unfold C;positivity
  let ι := min 1 (1/(4*K*C))
  have e : 0 < ι := lt_min one_pos (by positivity)
  refine ⟨ι,e,min_le_left _ _,?_⟩
  intro c n d s h o v
  obtain ⟨i,B,U⟩ := h.guided s (Nat.succ_pos _) p t u a b
  obtain ⟨z,Z⟩ := U.matching (s.weaken (Nat.succ_le_of_lt U.short))
  have J := (v z ⟨i,Nat.le_of_lt_succ U.short,Z.zero⟩).trans
    (mul_le_mul_of_nonneg_left Z.close l.le)
  change d ≤ K*(C*B^2) at J
  obtain ⟨R,f,Y,x,X,_⟩ := U.chart
  apply clear_at_inverse (mul_pos e o) (B:=‖deriv f 0‖)
  · have m : ι*(4*K*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [X,mul_le_mul_of_nonneg_left J e.le,mul_le_mul_of_nonneg_right m (sq_nonneg B)]
  rw [chart_size Y x]
  exact ⟨_,Y,x⟩

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
