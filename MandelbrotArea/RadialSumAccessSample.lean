module

public import MandelbrotArea.RadialSumAccessSpiral
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A periodic angle reached along a complex sequence of times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Access
open Julia Expansion Separation
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h : ℕ}
  {r R t s d ε M₀ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ}

/-- Evaluation at a scaled complex time. -/
@[expose] public def sample (c w : ℂ) (n i : ℕ) (z : ℂ) : ℂ :=
  external c (w * Complex.exp (-z/(n:ℂ)^i))

public lemma inverse_limit (C : Chart c p m R g) (b : x ∈ ball p R) (e : 0 < h) :
    Tendsto (fun i : ℕ ↦ g^[h*i] x) atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have a : Tendsto (fun i : ℕ ↦ h*i) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun i ↦ Nat.le_mul_of_pos_left i e) tendsto_id
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp a
  have l := t.const_mul R
  rw [mul_zero] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
    (fun _ ↦ dist_nonneg) (fun _ ↦ C.depth le_rfl b _)

public lemma arrive (s : c ∈ M) (C : Chart c p m R g) (f : 0 < m)
    (P : p ∈ body c) (t : p ∉ interior (body c)) :
    ∃ h : ℕ, 0 < h ∧ ∃ w B : ℂ, ‖w‖ = 1 ∧ w ^ (2^(m*h):ℕ) = w ∧ 0 < B.re ∧
      Tendsto (fun i ↦ sample c w (2^(m*h)) i B) atTop (𝓝 p) := by
  obtain ⟨x,h,U,e,v,a,b,j⟩ := connected_access s P t C
  obtain ⟨A,k⟩ := steps s C v a b j
  let W (i : ℕ) := Julia.coord c (g^[h*i] x)
  have z : W 0 = Julia.coord c x := by simp [W]
  have u : 0 < ‖W 0‖ := by rw [z,coord_norm]; exact value_pos _ _
  have l : ‖W 0‖ < 1 := by
    rw [z,coord_norm]
    exact lt_of_le_of_ne (value_le _ _) (mt (body_iff s).mpr (v b).2)
  have y : W 1 ^ (2^(m*h):ℕ) = W 0 := by
    rw [z]
    unfold W
    rw [mul_one,← coord_law,C.equation le_rfl (v b).1]
  obtain ⟨w,B,r,d,o,Q⟩ := spiral (Nat.one_lt_pow (Nat.mul_pos f e).ne' (by decide)) u l y k
  refine ⟨h,e,w,B,r,d,o,(inverse_limit C (v b).1 e).congr' (Eventually.of_forall ?_)⟩
  intro i
  dsimp only [sample]
  rw [← Q i]
  exact (invert s (escape_inverse C (v b) _)).symm

end Access

end
end MandelbrotArea.Periods.Renorm
