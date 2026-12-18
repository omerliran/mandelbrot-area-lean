module

public import MandelbrotArea.RescaleCentered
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
# Selection of a terminal pair with a separation bound on a larger disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

public lemma select {S : Set ℂ} (f : S.Finite) (a : x ∈ S) (b : y ∈ S)
    (e : y ≠ x) (q : 1 ≤ R) (p : 8*R * dist y x < r) :
    ∃ w ∈ S, ∃ z ∈ S, 0 < dist z w ∧ dist w x < r ∧
      ball w (4*(R*dist z w)) ⊆ ball x r ∧
      ∀ u ∈ S, u ∈ ball w (4*(R*dist z w)) → ∀ v ∈ S, u ≠ v →
        dist z w/2 ≤ dist u v := by
  classical
  let I := (f.toFinset ×ˢ f.toFinset).filter fun u ↦ u.2 ≠ u.1
  have mem (w z : ℂ) : (w,z) ∈ I ↔ w ∈ S ∧ z ∈ S ∧ z ≠ w := by
    simp only [I,Finset.mem_filter,Finset.mem_product,Set.Finite.mem_toFinset,and_assoc]
  let F := fun t : ℂ × ℂ ↦ (r-dist t.1 x)/dist t.2 t.1
  have m := (mem _ _).mpr ⟨a,b,e⟩
  obtain ⟨⟨w,z⟩,i,h⟩ := I.exists_max_image F ⟨_,m⟩
  obtain ⟨W,Z,t⟩ := (mem _ _).mp i
  have u := dist_pos.mpr t
  have d : 8*R < (r-dist w x)/dist z w :=
    lt_of_lt_of_le ((lt_div_iff₀ (dist_pos.mpr e)).mpr (by
      rw [dist_self,sub_zero];exact p) : 8*R < (r-dist x x)/dist y x) (h _ m)
  have g := (lt_div_iff₀ u).mp d
  have k := mul_pos (zero_lt_one.trans_le q) u
  have l : dist w x < r := by linarith only [g,k]
  refine ⟨w,W,z,Z,u,l,ball_subset_ball' (by linarith only [g,k]),?_⟩
  intro a' A H b' B E
  have j : (r-dist a' x)/dist b' a' ≤ (r-dist w x)/dist z w :=
    h _ ((mem _ _).mpr ⟨A,B,E.symm⟩)
  rw [dist_comm b' a',div_le_div_iff₀ (dist_pos.mpr E) u] at j
  have r' : (r-dist w x)/2 ≤ r-dist a' x := by
    linarith only [dist_triangle a' w x,mem_ball.mp H,g]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr l)
  linarith only [j,mul_le_mul_of_nonneg_right r' u.le]

/-- Two sufficiently close terminal zeros with an earlier zero-free
neighborhood yield a simultaneous window based at a genuine root. -/
public theorem exact_window (a : (quad c)^[n] x = 0) (b : (quad c)^[n] y = 0)
    (e : y ≠ x) (h : ∀ i < n, ∀ z ∈ ball x r, (quad c)^[i] z ≠ 0)
    (u : 0 < ε) (p : 0 < R) (k : 1 ≤ A) (l : R ≤ A) (q : 3*R ≤ A*ε)
    (f : 8*(margin A)^2 * dist y x < r) :
    ∃ w ∈ ball x r, (quad c)^[n] w = 0 ∧ ∃ v L, Window c n w v L R ε := by
  let S := {z | (quad c)^[n] z = 0}
  have g : S.Finite := (zeros_finite c n).subset (fun _ t ↦ ⟨_,le_rfl,t⟩)
  have o := one_le_pow₀ (margin_one k) (n:=2)
  obtain ⟨w,W,z,Z,v,d,t,j⟩ := select g a b e o f
  have s : Spacing c n w ((margin A)^2) (dist z w) :=
    ⟨W,o,v,fun i u _ a ↦ h i u _ (t a),
      fun _ e b _ _ z ↦ j _ b e _ z⟩
  exact ⟨w,mem_ball.mpr d,W,s.centered k u p l q Z rfl⟩

@[expose] public def rootCost (B : ℝ) := 8*(margin (576*width B))^2

public lemma rootCost_one (b : 144 ≤ B) : 1 ≤ rootCost B := by
  have t := margin_one (by linarith only [width_large b] : 1 ≤ 576*width B)
  unfold rootCost
  linarith only [one_le_pow₀ t (n:=2)]

public theorem PairAt.centered (b : 144 ≤ B)
    (v : PairAt c n K (rootCost B) d A x y) :
    ∃ w ∈ ball x (d/A), (quad c)^[n] w = 0 ∧ (∀ z ∈ zeros c n, dist w c ≤ (K+1)*dist z c) ∧
      ∃ v L, Window c n w v L (width B) (1/192) := by
  obtain ⟨p,e,u,z,l,f,g,j,k⟩ := v
  have t := one_pos.trans_le e
  have w : ∀ i < n, ∀ z ∈ ball x (d/A), (quad c)^[i] z ≠ 0 := by
    intro i h z q r
    have o := u z ⟨i,h.le,r⟩
    rw [dist_comm] at o
    have h' := o.trans (f _ ⟨i,h,r⟩)
    rw [dist_comm x] at h'
    exact (mem_ball.mp q).not_ge ((div_le_iff₀' t).mpr h')
  have h := width_large b
  have Q : rootCost B * dist y x < d/A := by
    rw [lt_div_iff₀ t];linarith only [k]
  obtain ⟨w',m',Z,v',W⟩ := exact_window z g j w (by norm_num : (0:ℝ) < 1/192)
    (zero_lt_one.trans_le h) (by linarith : 1 ≤ 576*width B) (by linarith) (by linarith) Q
  refine ⟨w',m',Z,?_,v',W⟩
  intro a o
  have b' := (mem_ball.mp m').le.trans (div_le_self p.le e)
  have NN : 0 ≤ K := nonneg_of_mul_nonneg_left (dist_nonneg.trans l) p
  linarith only [dist_triangle w' x c,b',l,u _ o,mul_le_mul_of_nonneg_left (u _ o) NN]

public theorem NearPair.centered (b : 144 ≤ B)
    (v : NearPair c n K (rootCost B)) :
    ∃ w, (quad c)^[n] w = 0 ∧ (∀ z ∈ zeros c n, dist w c ≤ (K+1)*dist z c) ∧
      ∃ v L, Window c n w v L (width B) (1/192) := by
  obtain ⟨d,A,x,y,t⟩ := v
  obtain ⟨w,_,z,v⟩ := t.centered b
  exact ⟨w,z,v⟩

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
