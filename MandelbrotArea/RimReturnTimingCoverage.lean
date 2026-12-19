module

public import MandelbrotArea.RimReturnTimingPlateau
public import MandelbrotArea.QuadHighCoverage
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Coverage from local radial progress after strict records
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Timing
open Surgery.VariableDisk QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {N J : ℕ} {ξ ω δ γ σ θ μ ρ : ℝ}

public lemma shallow (d : Contacts.Deep c n L) (w : 1 ≤ L) : Contacts.Deep c n 1 :=
  fun i h ↦ (mul_le_mul_of_nonneg_right w (norm_nonneg _)).trans (d i h)

/-- Any fixed power of the ratio of radii suffices. -/
public theorem paced (a : 1 ≤ A) (b : 0 < B) (v : 0 ≤ ξ) :
    ∃ L D : ℝ, 6000 ≤ L ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n L → Pace c n B ξ →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨m,t⟩ := exists_nat_gt (4*ξ)
  obtain ⟨K,p,G⟩ := fast b v t
  obtain ⟨L,D,u,d,h⟩ := High.exact_period a p m
  exact ⟨L,D,u,d,fun s m e k w ↦ h s m e k (G s (shallow k (by linarith)) w)⟩

public theorem uniform (a : 1 ≤ A) (b : 1 ≤ B) (v : 1 < T) (l : ℕ) :
    ∃ L D : ℝ, 6000 ≤ L ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → l < n →
      Strict c l → ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n L →
      Cadence c n l B T → ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨p,t⟩ := pow_unbounded_of_one_lt B v
  have r : 0 < B := zero_lt_one.trans_le b
  have j : p ≠ 0 := by rintro rfl;simpa using (b.trans_lt t).ne
  obtain ⟨L,D,u,d,h⟩ := paced a
    (by positivity : 0 < B*((l:ℝ)+1)) (by positivity : 0 ≤ (p:ℝ))
  exact ⟨L,D,u,d,fun s y k e g w ↦ h s (Nat.zero_le l |>.trans_lt y) e g
    (w.pace s k v.le b t.le j (shallow g (by linarith)) y)⟩

/-- Only the strict records after an arbitrary starting record need a subsequent
fixed-factor improvement within a fixed multiple of their time. -/
public theorem coverage (s : c ∉ attracting) (a : 1 ≤ A) (b : 1 ≤ B) (v : 1 < T)
    (e : Strict c l) (h : ∀ L : ℝ, 6000 ≤ L → ∃ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ A ∧ Contacts.Deep c n L ∧ Cadence c n l B T) :
    Ample c := by
  obtain ⟨L,D,u,d,k⟩ := uniform a b v l
  apply infinite_scores d
  intro t
  have y := (t.eventually_all (p:=fun H n ↦ period H ≤ n)).mpr
    (fun H _ ↦ eventually_ge_atTop (period H))
  obtain ⟨n,⟨E,g,w⟩,j,f⟩ := ((h L u).and_eventually ((eventually_gt_atTop l).and y)).exists
  obtain ⟨H,g,q⟩ := k s j e E g w
  have p := f H q
  omega

end Timing

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
