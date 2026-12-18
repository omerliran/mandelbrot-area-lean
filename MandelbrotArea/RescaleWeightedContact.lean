module

public import MandelbrotArea.RescaleWeightedCost
public import MandelbrotArea.RescaleRecordContact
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
# Isolation of a marked root at a weighted record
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
public theorem weighted_uniform (k : 1 ≤ K) (e : 0 < η) (a : η ≤ 1)
    (o : 0 < ι) (p : 1 ≤ A) :
    ∃ T : ℝ, Real.exp 10 ≤ T ∧
      ∀ {c z : ℂ} {n : ℕ} {d : ℝ}, NoShort c (n+1) → 0 < d → ClearDisk c n (ι*d) →
        WeightedLow c A (n+1) → z ∈ Tube c {y | Earlier c n y} K η d →
        CubicFloor (deviation c n) z (η*d) (d*‖dyn c n‖) T := by
  have h := a.trans k
  have l := one_pos.trans_le k
  let σ := min 1 (cut K η ι/(2*K))
  have v : 0 < σ := lt_min one_pos (div_pos (cut_pos e h o) (by positivity))
  have y : 2*σ*K ≤ cut K η ι := by
    rw [mul_assoc,mul_left_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let F := 64*A*(1+(4/ι)*(1+8*K))^3/σ
  let T := max (Real.exp 10) (max 1 F / η)
  have m : max 1 F ≤ T*η :=
    (div_le_iff₀ e).mp (le_max_right _ _)
  refine ⟨T,le_max_left _ _,?_⟩
  intro c z n d s t b j u
  exact weighted_floor s e h k t o b u v (min_le_left _ _) y p j
    ((le_max_left _ _).trans m) ((div_le_iff₀' (by positivity)).mp ((le_max_right _ F).trans m))

public theorem weighted_tube (k : 1 ≤ K) (e : 0 < η) (a : η ≤ 1)
    (o : 0 < ι) (p : 1 ≤ A) :
    ∃ α : ℝ, 0 < α ∧ ∀ {c w : ℂ} {n : ℕ} {d : ℝ},
      NoShort c (n+1) → 0 < d → ClearDisk c n (ι*d) → WeightedLow c A (n+1) →
      w ≠ c → (∀ δ : ℝ, 0 < δ → Crossing (Tube c {y | Earlier c n y} K η d) (δ*d) c w) →
      InjOn ((quad c)^[n]) (ball w (α*d)) := by
  have u : η/2 ≤ 1 := by linarith only [a]
  obtain ⟨T,b,h⟩ := weighted_uniform (by linarith only [k] : 1 ≤ K+1) (half_pos e) u o p
  obtain ⟨α,r,j⟩ := cubic_inj K (half_pos e) b
  refine ⟨α,r,?_⟩
  intro c w n d s m f H E U
  have i := norm_pos_iff.mpr (s.weaken (Nat.le_succ n)).nonzero
  have y := U _ (mul_pos step_pos (half_pos e))
  rw [mul_assoc] at y
  have t := j (regular c n) (mul_pos m i) m E (fun _ g ↦ g.1) y
    (initial m u (large_one b)) (fun _ g _ t ↦ h s m f H (expand_tube m a g t))
  exact fun _ v _ l g ↦ t v l (congrArg (· - critical n c) g)


open Schottky Contacts

public theorem weighted_contact (H : ℝ) (k : 1 ≤ K) (p : 1 ≤ A) :
    ∃ α : ℝ, 0 < α ∧ ∀ {c w : ℂ} {R r D : ℝ} {n : ℕ},
      NoShort c (n+1) → WeightedLow c A (n+1) → 0 < r → Core c R r D H →
      clear c R n → w ∈ marks c n R r → w ≠ c →
      (∀ y ∈ zeros c n, dist w c ≤ K*dist y c) →
      InjOn ((quad c)^[n]) (ball w (α*dist w c)) := by
  obtain ⟨ι,o,_,j⟩ := clear_nearby k (show 1 ≤ 100*A by linarith only [p])
  obtain ⟨B,η,a,b,r,h⟩ := contact_path H
  obtain ⟨α,v,u⟩ := weighted_tube (by linarith only [a] : 1 ≤ B) b r o p
  refine ⟨α,v,?_⟩
  intro c w R r D n s l t g e m y f
  exact u s (dist_pos.mpr y) (j s (l.nearby s p) (dist_pos.mpr y) f) l y (h t g e m y)

/-- Uniform isolation is needed only at the marked member of the pair. -/
public theorem weighted_isolated (H : ℝ) (k : 1 ≤ K) (p : 1 ≤ A) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c : ℂ} {R r D : ℝ} {n : ℕ},
      NoShort c (n+1) → WeightedLow c A (n+1) → 0 < r → Core c R r D H →
      clear c R n → ¬MarkedPair c n K M R r := by
  obtain ⟨α,v,u⟩ := weighted_contact H k p
  refine ⟨1/α,by positivity,?_⟩
  rintro c R r D n s l t g e ⟨d,B,w,y,m,i,j,h,z,b,_,f,y',a⟩
  have T := h w ⟨n,le_rfl,z⟩
  have P := i.trans_le T
  have S := u s l t g e m (dist_pos.mp P) (fun x q ↦
    b.trans (mul_le_mul_of_nonneg_left (h x q) (zero_le_one.trans k)))
  apply y'
  apply S _ (mem_ball_self (mul_pos v P)) (f.trans z.symm)
  rw [mem_ball]
  have Y : 1/α * dist y w < dist w c := by
    refine lt_of_le_of_lt ?_ (a.trans_le T)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) j) dist_nonneg
  rwa [one_div,inv_mul_lt_iff₀ v] at Y

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
