module

public import MandelbrotArea.SurgeryBlocksCoverage
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# A prescribed annular band of precritical points for each duration bound
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Blocks

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open SingleDeep
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public lemma empty_fence (h₀ : EmptyBand c p m K)
    (w : 10^130*r^2 ≤ K*dist (critical p c) c) :
    Fence c (critical p c) m r := by
  intro i l u t y G
  have b : EmptyBand c p (i+1) K := by
    rintro x ⟨j,d,e⟩
    exact h₀ _ ⟨j,by omega,e⟩
  have d := b.deep G (Nat.lt_succ_self i)
    (by linarith only [pow_le_pow_left₀ t.le y 2,w])
  linarith only [t,d]

public lemma empty_first (h₀ : EmptyBand c p m K) (s : c ∉ attracting)
    (o : 0 < r) (w : 10^130*r^2 ≤ K*dist (critical p c) c)
    (b : ∀ y, Earlier c (m/q) y → dist (critical p c) c ≤ K*dist y c) :
    First c (m/q) r := by
  refine ⟨s,o,?_⟩
  rintro y ⟨i,l,u⟩
  have t := (h₀ _ ⟨i,l.trans_le (Nat.div_le_self _ _),u⟩).resolve_left
    (b y ⟨i,l,u⟩).not_gt
  linarith only [w,t,sq_pos_of_pos o]

public theorem band (s : c ∈ exceptional) (h : ¬Ample c) (a : 1 ≤ A)
    (e : 0 < δ) (v : 0 < q) (B : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p →
      Low c A (p+m) → Stage c H m δ → Shield c H (m/q) B → ¬EmptyBand c p m K := by
  obtain ⟨D,d,u⟩ := Gap.Local.quiet_scaled (show 1 ≤ 2*A by linarith only [a]) e
  obtain ⟨β,j,_,F⟩ := control (by norm_num : (0:ℝ) < 1/2) (by norm_num) q
  let L := 268435456*A*D+1
  let K := max (max B 2) (10^130*(L/β))
  have z := one_pos.trans_le a
  have g := one_pos.trans_le d
  have o : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have x := one_pos.trans_le o
  have k : 2 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨N,f⟩ := eventually_atTop.1 (u s h (by positivity : 0 < 33554432*A))
  refine ⟨K,by linarith only [k],?_⟩
  filter_upwards [eventually_ge_atTop (N+2)] with p t
  rintro H m rfl w U₀ y E₀
  have b := Cascade.positive s.2 (period H-1)
  have r₀ := f (period H-1) (by omega)
  rw [Nat.sub_add_cancel (period_pos H)] at b r₀
  let r := Real.sqrt (L/β*dist (critical (period H) c) c)
  have P : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have Q : r^2 = L/β*dist (critical (period H) c) c := Real.sq_sqrt (by positivity)
  have V : 10^130*r^2 ≤ K*dist (critical (period H) c) c := by
    rw [Q,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) b.le
  have l := empty_first (q:=q) E₀ s.2 P V (fun x r ↦ (y x r).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) dist_nonneg))
  have W := F l (duration v m) (empty_fence E₀ V) z w b (E₀.away k)
  rw [Q,← mul_assoc,mul_div_cancel₀ _ j.ne'] at W
  obtain ⟨X,Y⟩ := Control.scaled s.2 z w b o (by unfold L;linarith only : 268435456*A*D < L) W
  exact (r₀ X Y).not_ge (U₀.first_only.gain s.2 e (by omega))

end Blocks

end
end MandelbrotArea.Periods.Surgery
