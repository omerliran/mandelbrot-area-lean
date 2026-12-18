module

public import MandelbrotArea.TailDistortion
public import MandelbrotArea.Renormalizations
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
A coverage criterion for actual quadratic-like levels.
Only the branch of the precritical point inside the chosen
restriction has to hit a center. Other centers of the same
period are allowed arbitrarily close.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm

variable {a c : ℂ} {r δ : ℝ} {n : ℕ} {U V : Set ℂ} {φ ψ g : ℂ → ℂ}

public theorem transported (u : Level c (n+1) U V) (h : Charts c n U V φ ψ)
    {x : ℂ} (p : x ∈ quad c '' U) (e : (quad c)^[n] x = 0) :
    inclusion φ ψ 0 ∈ disk ∧
    phaseValue c n x * (1-‖inclusion φ ψ 0‖)^14 ≤ 524288 := by
  let z := inclusion φ ψ 0
  have s : U ⊆ V := subset_closure.trans u.restriction.inside
  have l : z ∈ disk := h.inclusion_maps s Charts.center_mem
  have t := h.inclusion_center s
  have y : tailChart c n U ψ z = x := by
    rw [tailChart,comp_apply,show ψ z = 0 from t,← e]
    exact h.tail_injective.leftInvOn_invFunOn p
  have b := ChartsAt.phase h l t
  rw [y] at b
  have w := h.target_bound s u.critical u.restriction.compact
  refine ⟨l,?_⟩
  change phaseValue c n x * (1-‖z‖)^14 ≤ _
  change ‖dyn c (n+1)‖ * (1-‖z‖)^8 ≤ 8192 at w
  linarith [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (1-‖z‖)^8)]

@[expose] public def Anchored (c : ℂ) (n : ℕ) (δ : ℝ) : Prop :=
  ∃ U V φ ψ a r g, Level c (n+1) U V ∧ Charts c n U V φ ψ ∧
    δ ≤ 1-‖inclusion φ ψ 0‖ ∧ Anchor a r n g ∧
    4000000*(n+1:ℝ)^2*dist c a ≤ r ∧ g c ∈ quad c '' U

public theorem Anchored.bound (h : Anchored c n δ) (y : 0 < δ) :
    ∃ C : ↑components, Periods.period C = n+1 ∧ score c C ≤ (2097152/δ^14)^2 := by
  obtain ⟨U,V,φ,ψ,a,r,g,v,b,p,t,w,hg⟩ := h
  obtain ⟨C,k,d,j⟩ := root_index t.closed t.first
  refine ⟨C,k,?_⟩
  have q := transported v b hg (t.pull.ends c (t.sub (t.hit w)))
  have e : phaseValue c n (g c) ≤ 524288/δ^14 := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y.le p 14)
      (by unfold phaseValue; positivity)).trans q.2
  have f : (1:ℝ) ≤ 524288/δ^14 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_one₀ y.le (show δ ≤ 1 by linarith [norm_nonneg (inclusion φ ψ 0)])).trans
      (by norm_num)
  rw [score,d,j]
  apply pow_le_pow_left₀ (by positivity)
  exact (t.estimate w).trans ((mul_le_mul_of_nonneg_left (max_le f e)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

public theorem coverage (p : 0 < δ) (h : ∃ᶠ n : ℕ in atTop, Anchored c n δ) :
    c ∈ exceptional ∧ Ample c := by
  obtain ⟨q,m,t⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  have v : UnboundedLevels c := frequently_atTop.mpr fun i ↦ by
    obtain ⟨U,V,_,_,_,_,_,k,_⟩ := t i
    exact ⟨q i+1,(m.id_le i).trans (Nat.le_succ _),U,V,k⟩
  choose C per b using fun j ↦ (t j).bound p
  have d : Injective C := fun _ _ e ↦
    m.injective (Nat.succ.inj ((per _).symm.trans ((congrArg Periods.period e).trans (per _))))
  exact ⟨v.infinite.exceptional_mem,ample_of_scores C d
    (show 0 < (2097152/δ^14)^2 by positivity) fun j ↦
    (b j).trans (le_mul_of_one_le_right (by positivity) (by simp))⟩

end
end MandelbrotArea.Rigidity
