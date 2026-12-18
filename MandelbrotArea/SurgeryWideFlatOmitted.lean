module

public import MandelbrotArea.SurgeryWideFlatFloor
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Excluding short near identities at every scale with only precritical clearance
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace WideFlat

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}

public theorem root_free (b : 1 ≤ B) (a : 0 < α) (e : α ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {q : ℕ} {r : ℝ},
      InfiniteReturns c → 0 < q → 0 < r → Shield c q r B →
      dist x c = r^2 → ¬Extension.Disk c x q r (α/32) θ := by
  obtain ⟨σ,p,l,G⟩ := nearby_core b
  let T := 1/σ^2
  have t : 1 ≤ T := by
    unfold T
    rw [one_le_div (by positivity)]
    exact pow_le_one₀ p.le l
  obtain ⟨θ,v,U⟩ := no_disk t a e
  refine ⟨θ*σ^2,by positivity,?_⟩
  intro c x q r s y r₀ h g d
  have u : (σ*r)^2 ≤ r^2 := pow_le_pow_left₀ (mul_pos p r₀).le
    (mul_le_of_le_one_left r₀.le l) 2
  have j : T*(σ*r)^2 = r^2 := by unfold T;field_simp
  let I := (Finset.range (q+1)).filter fun i ↦ dist (critical i c) c ≤ 2*r^2
  have v : I.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by change dist c c ≤ _;rw [dist_self]; positivity⟩⟩
  obtain ⟨k,k₀,K⟩ := Finset.exists_max_image I id v
  obtain ⟨m,f⟩ := Finset.mem_filter.mp k₀
  have w := G s.exceptional_mem.2 r₀ h (Nat.le_of_lt_succ (Finset.mem_range.mp m)) f
  have H : Trim c k q (σ*r) T := by
    refine ⟨w,?_⟩
    intro i o z
    exact K i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by linarith only [z,u,j]⟩)
  apply U H s y (u.trans_eq g.symm) (g.trans j.symm).le
  intro z m
  apply (d z (closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left u (by positivity)) m)).trans
  exact le_of_eq (by ring)

end WideFlat

end
end MandelbrotArea.Periods.Surgery
