module

public import MandelbrotArea.SurgeryWideFlatScaled
public import MandelbrotArea.RimReturnGapPowerFlatEarly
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
# A uniform annulus free of critical images through the selected initial depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace EarlySplit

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
open WideFlat Gap.ContactsAtScale

public theorem core (b : 1 ≤ B) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 3 ∧ ∀ {c : ℂ} {m : ℕ} {r : ℝ},
      c ∉ attracting → 0 < r → Shield c m r B →
      ∃ k ≤ m, Extension.Base c k (σ*r) ∧ ∀ j < m, ‖critical j c‖ ≤ 3*r → j < k := by
  obtain ⟨a,p,o,F⟩ := nearby_core (show 1 ≤ 9*B by linarith only [b])
  refine ⟨a*3,by positivity,by linarith only [o],?_⟩
  intro c m r s r₀ h
  have v : Shield c m (3*r) (9*B) := fun y l ↦ by linarith only [h y l]
  let I := (Finset.range (m+1)).filter fun i ↦ dist (critical i c) c ≤ 2*(3*r)^2
  have i : I.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by change dist c c ≤ _;rw [dist_self]; positivity⟩⟩
  obtain ⟨k,k₀,K⟩ := Finset.exists_max_image I id i
  obtain ⟨l,d⟩ := Finset.mem_filter.mp k₀
  have g := Nat.le_of_lt_succ (Finset.mem_range.mp l)
  refine ⟨k,g,?_,?_⟩
  · rw [mul_assoc]
    exact F s (by positivity) v g d
  intro j t u
  apply Nat.succ_le_iff.mp
  apply K (j+1)
  rw [Finset.mem_filter,square_distance]
  exact ⟨Finset.mem_range.mpr (by omega),
    by linarith only [pow_le_pow_left₀ (norm_nonneg _) u 2,sq_nonneg r]⟩

public theorem hole (b : 1 ≤ B) (d : 0 < δ) (t : δ ≤ 1/4) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c x : ℂ} {m : ℕ} {r : ℝ},
      InfiniteReturns c → 0 < r → Shield c m r B → ‖x‖ = r →
      ∃ R ∈ Icc (δ*r) (2*δ*r), ∀ j < m, η*R ≤ |dist (critical j c) x-R| := by
  obtain ⟨σ,p,u,F⟩ := core b
  obtain ⟨θ,v,G⟩ := Sweep.empty (show 1 ≤ 3/σ from (one_le_div p).mpr u)
    (show 0 < δ/σ by positivity)
  let η := min 1 (θ*σ)
  have e : 0 < η := lt_min one_pos (mul_pos v p)
  refine ⟨η,e,?_⟩
  intro c x m r s a h o
  obtain ⟨k,_,H,K⟩ := F s.exceptional_mem.2 a h
  obtain ⟨i,l,W⟩ := G H s _ (Sweep.distance_test x) 0
  let R := i*δ*r
  have q : R ≤ 2*δ*r := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right l.2 d.le) a.le
  have f : δ*r ≤ R := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_right l.1 (mul_pos d a).le]
  refine ⟨R,⟨f,q⟩,?_⟩
  intro j z
  by_contra! Z
  have J : R ≤ r/2 := by linarith only [q,mul_le_mul_of_nonneg_right t a.le]
  have A : ‖critical j c‖ ≤ 3*r := by
    have X := dist_triangle (critical j c) x 0
    rw [dist_zero_right,dist_zero_right] at X
    linarith only [X,o,J,(abs_lt.mp Z).2,a,
      mul_le_of_le_one_left ((mul_pos d a).le.trans f)
        (show η ≤ 1 from min_le_left _ _)]
  have D := W j (K j z A).le (by rw [← mul_assoc,div_mul_cancel₀ _ p.ne']; exact A)
  rw [show (0+i*(δ/σ))*(σ*r)=R by unfold R; rw [zero_add]; field_simp] at D
  linarith only [D,Z,mul_le_mul_of_nonneg_left J e.le,
    mul_le_mul_of_nonneg_right (show η ≤ θ*σ from min_le_right _ _) a.le,mul_pos e a]

end EarlySplit

end
end MandelbrotArea.Periods.Surgery
