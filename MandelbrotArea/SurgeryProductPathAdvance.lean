module

public import MandelbrotArea.SurgeryProductPathLegs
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
# A local product test at the end of a single block
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductPath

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

@[expose] public def Gate (c : ℂ) (m n : ℕ) (d σ T : ℝ) :=
  Allowed c (critical n c) (n-m) (σ*d*‖dyn c n‖) (T*(d*‖dyn c n‖))

public theorem advance (K : ℝ) (p : 0 < ι) (a : 0 < ε) (q : ι ≤ η)
    (v : η ≤ 1) (o : 0 < σ) :
    ∃ T α δ : ℝ, 1 ≤ T ∧ 0 < α ∧ α ≤ η ∧ 0 < δ ∧
      ∀ {c : ℂ} {d : ℝ} {m j n : ℕ}, c ∉ attracting → j+m ≤ n → 0 < d →
        c ∈ lane c n K η d → Station c n m K η d ι ε → Gate c m (j+m) d σ T →
        Station c n (j+m) K η d α δ := by
  obtain ⟨C,γ,u,t,G⟩ := legs K p a q
  have U := one_pos.trans_le u
  have R : ι/(4*C) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [q,v,u])
  obtain ⟨T,β,r,y,b,w,W⟩ := LocalProduct.station u (by positivity) R o 1
  refine ⟨T,min (ι/16) (β/(2*C)),min γ (min (ι/16) (r/(2*C))),y,by positivity,
    (min_le_left _ _).trans (by linarith only [p,q]),by positivity,?_⟩
  intro c d m j n s k D e I Y x path
  let M := ‖deriv ((quad c)^[j]) (critical m c)‖
  let L := ‖deriv ((quad c)^[m]) c‖
  have E : L = ‖dyn c m‖ := by unfold L;rw [(state _ _ _).2.deriv];rfl
  have f : (quad c)^[j] (critical m c) = critical (j+m) c := by
    rw [critical_eq,critical_eq,iterate_add_apply]
  have N : ‖dyn c (j+m)‖ = M*L := by rw [E,dyn_add,norm_mul]
  have Q : 0 < L := by rw [E];exact norm_pos_iff.mpr (no_short_of_out s m).nonzero
  have l : 0 < M := pos_of_mul_pos_left
    ((norm_pos_iff.mpr (no_short_of_out s (j+m)).nonzero).trans_eq N) Q.le
  have h : Allowed c ((quad c)^[j] (critical m c)) j (σ*(d*L)*M) (T*(d*L*M)) := by
    rw [Gate,N,Nat.add_sub_cancel_right] at Y
    rw [f,show σ*(d*L)*M = σ*d*(M*L) by ring,show d*L*M = d*(M*L) by ring]
    exact Y
  have J := G k D e I (path.enlarge (mul_le_mul_of_nonneg_right (min_le_left _ _) D.le))
  have Z := carry (iterate_entire c m) p D U t (fun _ u ↦ G k D e I u) w path
  have P := J.tube (iterate_entire c m) p D U
  rw [← critical_eq m c] at Z P
  have V := W s l (mul_pos D Q) h le_rfl (by rw [one_mul]) P Z
  rw [iterate_add]
  exact J.combine (iterate_entire c m) p D U Q V

end ProductPath

end
end MandelbrotArea.Periods.Surgery
