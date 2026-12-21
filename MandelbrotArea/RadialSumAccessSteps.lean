module

public import MandelbrotArea.RadialSumAccessCommon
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
# Coherent steps in the external coordinate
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

open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere

public lemma coord_step (c z : ℂ) : Julia.coord c (quad c z) = Julia.coord c z ^ 2 := by
  have heq := (superF 2).bottcher_eqn (c:=c) (z:=(z:𝕊))
  have hq : ((quad c z : ℂ) : 𝕊) = f 2 c (z:𝕊) := by
    have h1 := f_f'_iter (c:=c) (d:=2) 1 (z:=z)
    simpa [quad, f'] using h1.symm
  rw [Julia.coord,hq,heq]
  rfl

public lemma coord_law (c z : ℂ) (i : ℕ) :
    Julia.coord c ((quad c)^[i] z) = Julia.coord c z ^ 2^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply',coord_step,ih,pow_succ (2:ℕ),pow_mul]

public lemma escape_inverse (C : Chart c p m R g)
    (l : x ∈ ball p R \ body c) (i : ℕ) : g^[i] x ∉ body c :=
  fun u ↦ l.2 ((C.equation le_rfl l.1 i) ▸
    (show (quad c)^[m*i] (g^[i] x) ∈ body c from forward u _))

/-- The orbit in external coordinates has compatible logarithmic increments. -/
public theorem steps (s : c ∈ M) (C : Chart c p m R g)
    (v : U ⊆ ball p R \ body c) (a : IsPreconnected U) (b : x ∈ U) (j : g^[h] x ∈ U) :
    ∃ A : ℂ, ∀ i : ℕ, Julia.coord c (g^[h*(i+1)] x) =
      Julia.coord c (g^[h*i] x) * Complex.exp (A/((2^(m*h) : ℕ):ℂ)^i) := by
  let Y (i : ℕ) (z : ℂ) := Julia.coord c (g^[h*i] z)
  have E (i) : ContinuousOn (Y i) (ball p R \ body c) := by
    intro z u
    have T := C.analytic.continuousOn.iterate (C.maps le_rfl) (h*i)
    exact (coord_cont s (escape_inverse C u (h*i))).comp_continuousWithinAt
      (T.mono sdiff_subset z u)
  have F (i) (z) (_ : z ∈ ball p R \ body c) : Y i z ≠ 0 := by
    apply norm_pos_iff.mp
    unfold Y
    rw [coord_norm]
    exact value_pos _ _
  have T (i) (z) (u : z ∈ ball p R \ body c) : Y i z ^ ((2^(m*h) : ℕ)^i) = Y 0 z := by
    unfold Y
    rw [← pow_mul,mul_assoc,← coord_law,C.equation le_rfl u.1]
    simp
  obtain ⟨A,D⟩ := common_logs (isOpen_ball.sdiff (body_compact s).isClosed)
    (show 0 < (2:ℕ)^(m*h) by positivity) E F T a v b j
  exact ⟨A,fun i ↦ by rw [Nat.mul_succ,iterate_add_apply]; exact D i⟩

end Access

end
end MandelbrotArea.Periods.Renorm
