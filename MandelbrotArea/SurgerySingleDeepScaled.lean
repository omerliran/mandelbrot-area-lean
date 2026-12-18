module

public import MandelbrotArea.SurgerySingleDeepLarge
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
# Large disks prevent a fixed gain
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


public lemma Control.scaled (s : c ∉ attracting) (a : 0 < A)
    (w : Low c A (p+m)) (x : 0 < dist (critical p c) c)
    (o : 1 ≤ L) (l : 268435456*A*B < L) (t : Control c p m A (L*dist (critical p c) c)) :
    ‖dyn c p‖ ≤ 33554432*A ∧ Gap.Local.Scaled c p (2*A) B := by
  have u := t.slope
  rw [min_eq_right (le_mul_of_one_le_left x.le o)] at u
  refine ⟨le_of_mul_le_mul_left (by rwa [mul_comm _ (33554432*A)]) x,?_⟩
  have y := norm_pos_iff.mpr (no_short_of_out s p).nonzero
  intro i j k
  apply Younger.shift s a.le w j
  apply (physical_growth (fun x _ ↦ iterate_entire c m x (mem_univ _)) t.disk ?_).2
  rw [lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right l (mul_pos x y),mul_le_mul_of_nonneg_left k a.le]

public theorem band (s : c ∈ exceptional) (h : ¬Ample c) (a : 1 ≤ A)
    (e : 0 < δ) (B : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p →
      Low c A (p+m) → Stage c H m δ → Shield c H (m/2) B → ¬EmptyBand c p m K := by
  obtain ⟨D,d,u⟩ := Gap.Local.quiet_scaled (show 1 ≤ 2*A by linarith only [a]) e
  let L := 268435456*A*D+1
  let K := max (max B 2) (10^145*L)
  have v := one_pos.trans_le a
  have g := one_pos.trans_le d
  have o : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have k : 2 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨N,f⟩ := eventually_atTop.1 (u s h (by positivity : 0 < 33554432*A))
  refine ⟨K,by linarith only [k],?_⟩
  filter_upwards [eventually_ge_atTop (N+2)] with p t
  rintro H m rfl w U₀ y z
  have b := Cascade.positive s.2 (period H-1)
  have q := f (period H-1) (by omega)
  rw [Nat.sub_add_cancel (period_pos H)] at b q
  have l := z.large s.2 v w b k (one_pos.trans_le o) (le_max_right _ _)
    (fun x j ↦ (y x j).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) dist_nonneg))
  obtain ⟨X,Y⟩ := Control.scaled s.2 v w b o (by unfold L;linarith only : 268435456*A*D < L) l
  exact (q X Y).not_ge (U₀.first_only.gain s.2 e (by omega))

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
