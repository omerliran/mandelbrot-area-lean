module

public import MandelbrotArea.SurgeryWideFlatInitial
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
# Geometric summation over orbit visits near an omitted target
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

@[expose] public def tariff (q M₀ : ℕ) := (q:ℝ)*(2*M₀)

variable {M₀ : ℕ}

public theorem Packed.mass (h : Packed M₀ ε) (s : c ∉ attracting)
    (r₀ : 0 < R) (w₀ : Start c y m R) (u₀ : ¬Return c y m R ε)
    (e : ∀ i ∈ I, i < q*m)
    (l₀ : ∀ i ∈ I, dist (critical i c) y ≤ R/1000000000)
    (p : 0 < D) (v : ∀ i ∈ I, D ≤ ‖dyn c i‖) :
    (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ 2*tariff q M₀ / D := by
  induction I using Finset.strongInductionOn generalizing D with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|a
    · simp only [Finset.sum_empty]
      unfold tariff
      positivity
    obtain ⟨k,z,w⟩ := I.exists_min_image (fun i ↦ ‖dyn c i‖) a
    let L := ‖dyn c k‖
    have l : 0 < L := norm_pos_iff.mpr (no_short_of_out s k).nonzero
    let f := fun i ↦ ‖dyn c i‖ ≤ 16*L
    let J := I.filter f
    let V := I.filter (fun i ↦ ¬f i)
    have u : V ⊂ I := by
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro d
      have c' : ¬ f k := (Finset.mem_filter.mp (d z)).2
      exact c' (show L ≤ 16*L by linarith only [l])
    have r : ∀ i ∈ V, 16*L ≤ ‖dyn c i‖ := fun i a ↦
      le_of_not_ge (Finset.mem_filter.mp a).2
    have Y := ih V u (fun i a ↦ e i (u.1 a))
      (fun i a ↦ l₀ i (u.1 a)) (by positivity) r
    have X : (J.card:ℝ) ≤ tariff q M₀ := by
      have t : ∀ i ∈ J, L ≤ ‖dyn c i‖ ∧ ‖dyn c i‖ ≤ ((2:ℕ):ℝ)^4*L := by
        intro i a
        obtain ⟨x,y⟩ := Finset.mem_filter.mp a
        refine ⟨w i x,?_⟩
        norm_num
        exact y
      unfold tariff
      exact_mod_cast h.blocks (q:=q) (N:=2) (I:=J) r₀ l w₀ u₀ (fun i a ↦ l₀ i (Finset.mem_filter.mp a).1) t
        (fun i a ↦ e i (Finset.mem_filter.mp a).1)
    have Z : (∑ i ∈ J, ‖dyn c i‖⁻¹) ≤ tariff q M₀ / L := by
      rw [div_eq_mul_inv]
      apply le_trans _ (mul_le_mul_of_nonneg_right X (inv_nonneg.mpr l.le))
      simpa only [Finset.sum_const,nsmul_eq_mul,one_div] using
        (Finset.sum_le_sum (s:=J) (fun i a ↦
          one_div_le_one_div_of_le l (w i (Finset.mem_filter.mp a).1)) :
          (∑ i ∈ J, 1 / ‖dyn c i‖) ≤ ∑ _i ∈ J, 1 / L)
    have H : 0 ≤ tariff q M₀ := by unfold tariff; positivity
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*tariff q M₀) p
      (show D ≤ L from v k z))
    rw [← Finset.sum_filter_add_sum_filter_not I f]
    apply le_trans (add_le_add Z Y)
    field_simp
    linarith only [H]

public lemma Packed.spend (h : Packed M₀ ε) (s : c ∉ attracting)
    (f : 0 < R) (w : Start c y m R) (u : ¬Return c y m R ε)
    (a : T ≤ R/1000000000) (l : n ≤ q*m)
    (p : 0 < D) (v : ∀ i < n, dist (critical i c) y ≤ T → D ≤ ‖dyn c i‖) :
    MassLift.spend c y T n ≤ 2*tariff q M₀ / D := by
  let f₀ := fun i ↦ dist (critical i c) y ≤ T
  let I := (Finset.range n).filter f₀
  have z (i) (u : i ∈ I) : i < n ∧ dist (critical i c) y ≤ T := by
    obtain ⟨w,a⟩ := Finset.mem_filter.mp u
    exact ⟨Finset.mem_range.mp w,a⟩
  have q' : MassLift.spend c y T n = ∑ i ∈ I, ‖dyn c i‖⁻¹ := by
    rw [MassLift.spend,show I = (Finset.range n).filter f₀ from rfl,Finset.sum_filter]
    rfl
  rw [q']
  exact h.mass s f w u (fun i k ↦ (z i k).1.trans_le l)
    (fun i k ↦ (z i k).2.trans a) p (fun i k ↦ v i (z i k).1 (z i k).2)

public theorem Packed.pair (h : Packed M₀ ε) (s : c ∉ attracting)
    (f : 0 < R) (w : Start c y m R) (u : ¬Return c y m R ε)
    (b : T ≤ R/1000000000) (l : n ≤ q*m)
    (p : 0 < r) (a : 0 < A)
    (g : 2*tariff q M₀*A*‖critical k c‖^2 < r*MassLift.spend c y T n) :
    ∃ i < n, dist (critical i c) y ≤ T ∧ A*(‖critical k c‖^2*‖dyn c i‖) < r := by
  by_contra! e
  have v := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s k))
  have d := div_pos p (mul_pos a v)
  have y₀ := h.spend s f w u b l d (fun i l d ↦
    (div_le_iff₀ (mul_pos a v)).mpr (by linarith only [e i l d]))
  rw [div_div_eq_mul_div,le_div_iff₀ p] at y₀
  linarith only [g,y₀]

end WideFlat

end
end MandelbrotArea.Periods.Surgery
