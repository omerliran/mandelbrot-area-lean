module

public import MandelbrotArea.JuliaRays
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniformly short segments along every external ray

We cut a fixed compact annulus into finitely many pieces before
pulling back. The number of pieces is independent of the accuracy
required in the inverse image.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public lemma accumulate (F : ℝ → ℂ) (p : 0 < δ) (v : 0 ≤ ε)
    (h : ∀ r s, a ≤ r → r ≤ s → s ≤ b → s-r ≤ δ → dist (F r) (F s) ≤ ε)
    (l : a ≤ t) (m : t ≤ u) (k : u ≤ b) (d : u-t ≤ (n:ℝ)*δ) :
    dist (F t) (F u) ≤ (n:ℝ)*ε := by
  induction n generalizing t with
  | zero =>
    norm_num at d
    rw [show t = u by linarith,dist_self]
    simp
  | succ n ih =>
    push_cast at d ⊢
    by_cases q : u-t ≤ δ
    · exact (h t u l m k q).trans (by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)])
    have g := h t (t+δ) l (by linarith) (by linarith) (by linarith)
    exact (dist_triangle _ (F (t+δ)) _).trans (by
      linarith [ih (by linarith : a ≤ t+δ) (by linarith) (by linarith)])

public lemma Shrinking.uniform_steps (h : Shrinking c)
    (v : 0 < a) (b : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖ = 1 →
      ∀ t u : ℝ, a ≤ 2^n*t → t ≤ u → 2^n*u ≤ b → 2^n*(u-t) ≤ δ →
      dist (path c w t) (path c w u) < ε := by
  obtain ⟨r,d,f⟩ := h.compact (value_compact c (Real.exp_pos (-b)))
  have cp := (isCompact_sphere (0:ℂ) 1).prod (isCompact_Icc (a:=a) (b:=b))
  have co : ContinuousOn (fun y : ℂ × ℝ ↦ path c y.1 y.2)
      (sphere 0 1 ×ˢ Icc a b) := by
    rintro ⟨w,t⟩ ⟨hw,ht⟩
    exact (path_cont h.mem (by simpa using hw) (v.trans_le ht.1)).continuousWithinAt
  obtain ⟨δ,g,D⟩ := uniformContinuousOn_iff.mp
    (cp.uniformContinuousOn_of_continuous co) r d
  refine ⟨δ/2,by positivity,fun ε p ↦ ?_⟩
  filter_upwards [f ε p] with n m w k t u l q s y
  have A : 0 < (2:ℝ)^n := by positivity
  have T : 0 < t := pos_of_mul_pos_right (v.trans_le l) A.le
  let W := w^(2^n:ℕ)
  have J : W ∈ sphere (0:ℂ) 1 := by simpa [W] using elevated k n
  have E : path c W (2^n*t) ∈ {z | Real.exp (-b) ≤ value c z} := by
    change Real.exp (-b) ≤ value c _
    rw [path_value h.mem (elevated k n) (v.trans_le l)]
    exact Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left q A.le).trans s))
  refine m _ E _ (isPreconnected_Icc.image _ (path_on h.mem k T)) ?_
    _ (mem_image_of_mem _ (left_mem_Icc.mpr q))
    _ (mem_image_of_mem _ (right_mem_Icc.mpr q))
  rintro _ ⟨z,⟨i,j⟩,rfl⟩
  dsimp only
  rw [path_iter h.mem k (T.trans_le i),mem_ball]
  have L := mul_le_mul_of_nonneg_left i A.le
  have R := mul_le_mul_of_nonneg_left j A.le
  refine D (W,2^n*z) ⟨J,l.trans L,R.trans s⟩ (W,2^n*t) ⟨J,l,L.trans (R.trans s)⟩ ?_
  simp only [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr L)]
  rw [mul_sub] at y
  exact max_lt g (by linarith)

public theorem Shrinking.annulus (h : Shrinking c)
    (v : 0 < a) (b : ℝ) (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖ = 1 →
      ∀ t u : ℝ, a ≤ 2^n*t → t ≤ u → 2^n*u ≤ b →
        dist (path c w t) (path c w u) < ε := by
  obtain ⟨δ,d,f⟩ := Shrinking.uniform_steps h v b
  obtain ⟨m,l⟩ := exists_nat_gt ((b-a)/δ)
  let η := ε/((m:ℝ)+1)
  have u : 0 < η := by unfold η; positivity
  filter_upwards [f η u] with n t w k r s i j q
  have A : 0 < (2:ℝ)^n := by positivity
  have D : s-r ≤ (m:ℝ)*(δ/2^n) := by
    rw [← mul_div_assoc,le_div_iff₀ A,mul_comm, mul_sub]
    linarith [(div_lt_iff₀ d).mp l]
  have H (x y) (hx : r ≤ x) (xy : x ≤ y) (hy : y ≤ s)
      (a : y-x ≤ δ/2^n) : dist (path c w x) (path c w y) ≤ η := by
    have yx := (le_div_iff₀ A).mp a
    rw [mul_comm] at yx
    exact (t w k x y (i.trans (mul_le_mul_of_nonneg_left hx A.le)) xy
      ((mul_le_mul_of_nonneg_left hy A.le).trans q) yx).le
  apply (accumulate _ (by positivity) u.le H le_rfl j le_rfl D).trans_lt
  have a : ((m:ℝ)+1)*η = ε := by unfold η; field_simp
  linarith

public lemma uniform_steps (h : ReturnJet.finiteCritical c) (e : c ∉ centers)
    (v : 0 < a) (b : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖ = 1 →
      ∀ t u : ℝ, a ≤ 2^n*t → t ≤ u → 2^n*u ≤ b → 2^n*(u-t) ≤ δ →
      dist (path c w t) (path c w u) < ε :=
  Shrinking.uniform_steps (finite_shrinking h e) v b

public theorem annulus (h : ReturnJet.finiteCritical c) (e : c ∉ centers)
    (v : 0 < a) (b : ℝ) (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w‖ = 1 →
      ∀ t u : ℝ, a ≤ 2^n*t → t ≤ u → 2^n*u ≤ b →
        dist (path c w t) (path c w u) < ε :=
  Shrinking.annulus (finite_shrinking h e) v b p

end
end MandelbrotArea.Periods.Renorm.Julia
