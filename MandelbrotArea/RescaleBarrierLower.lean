module

public import MandelbrotArea.RescaleBarrierChain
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

/-!
# A lower derivative bound propagated across the same connected set
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Barrier
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S : Set ℂ}

@[expose] public def Stable (a : ℂ) (i n : ℕ) (B : ℝ) : Prop :=
  AtScale a i n B ∧ 1 ≤ B*‖dyn a (i+1)‖

public lemma relax (h : Stable a i n A) (e : A ≤ B) : Stable a i n B :=
  ⟨increase h.1 e,h.2.trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))⟩

public theorem transfer (l : 1 ≤ L) (b : 1 ≤ B) :
    ∃ C : ℝ, B ≤ C ∧ ∀ {c a x : ℂ} {n i : ℕ} {D : ℝ}, c ∉ attracting → 0 < D →
      dist c a ≤ L*D → clear a (6*D) (n+1) → i ≤ n → Stable a i n B →
      dist a x ≤ D → Stable x i n C := by
  obtain ⟨U,u,F⟩ := move l b
  have k := b.trans u
  let M := 256*(1+U*(32*(L+2+1)*10^121))*U
  have m : 0 < M := by unfold M;positivity
  have g : 1 < M*B+1 := lt_add_of_pos_left _ (by positivity)
  let C := Real.exp (2*Real.log (M*B+1)*1)*B
  refine ⟨max U C,u.trans (le_max_left _ _),?_⟩
  intro c a x n i D s p d w e h j
  have Q (z) (t : z ∈ ball a (2*D)) : AtScale z i n U := by
    apply F s (by positivity : 0 < 2*D)
      (d.trans (mul_le_mul_of_nonneg_left (by linarith only [p]) (zero_le_one.trans l)))
      _ e h.1 (by rw [dist_comm];exact (mem_ball.mp t).le)
    rwa [show 3*(2*D)=6*D by ring]
  let f := fun z ↦ (dyn z (i+1))⁻¹
  have H (z) (t : z ∈ ball a (2*D)) : clear z D (n+1) :=
    fun y q ↦ w y (ball_subset_ball' (by linarith only [mem_ball.mp t,p] :
      D+dist z a ≤ 6*D) q)
  have R (z) (t : z ∈ ball a (2*D)) : dyn z (i+1) ≠ 0 :=
    dyn_before_return (fun i y ↦ H z t _ (mem_ball_self p) _ (by omega))
  have Z (z) (t : z ∈ ball a (2*D)) : 1 ≤ M*‖f z‖ := by
    unfold f
    rw [norm_inv,← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr (R z t)),one_mul]
    apply slope s p (by linarith only [l] : 1 ≤ L+2) _ (H z t) k (Q z t) e
    linarith only [dist_triangle c a z,d,mem_ball.mp t,dist_comm a z]
  have P : 0 < 2*D := by positivity
  have A : AnalyticOnNhd ℂ f (ball a (2*D)) :=
    fun z t ↦ (dyn_analytic z _).inv (R z t)
  have N : ‖f a‖ ≤ B := by
    unfold f
    rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (R a (mem_ball_self P)))]
    exact h.2
  have X : x ∈ ball a (2*D) := mem_ball.mpr (by rw [dist_comm];linarith only [j,p])
  have J := Contacts.harnack P m g A Z ((mul_le_mul_of_nonneg_left N m.le).trans
    (le_add_of_nonneg_right zero_le_one)) X (T:=1) (by linarith only [j])
  have V : ‖f x‖ ≤ max U C := (J.trans (mul_le_mul_of_nonneg_left N
    (Real.exp_pos _).le)).trans (le_max_right _ _)
  unfold f at V
  rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (R x X))] at V
  exact ⟨increase (Q _ X) (le_max_left _ _),V⟩

public theorem stable (l : 1 ≤ L) (b : 1 ≤ B) :
    ∃ C : ℝ, B ≤ C ∧ ∀ {c a x : ℂ} {n i : ℕ} {D : ℝ} {S : Set ℂ},
      c ∉ attracting → 0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S →
      (∀ y ∈ S, clear y (6*D) (n+1)) → i ≤ n → a ∈ S → x ∈ S →
      Stable a i n B → Stable x i n C :=
  carry (M:=6) (fun h w ↦ relax h w) l b (fun _ u ↦ transfer l u)

end Barrier

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
