module

public import MandelbrotArea.ConnectedContraction
public import MandelbrotArea.Nesting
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A univalent return with a compact invariant set

The inverse is a strict holomorphic self-map after taking a finite
iterate on a suitable neighborhood. Connectedness replaces any
regularity requirement on the compact set.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

public lemma onto (t : Continuous f) (o : IsOpenMap f) (u : IsOpen U)
    (k : IsCompact (filled f U)) (s : IsPreconnected (filled f U)) :
    SurjOn f (filled f U) (filled f U) := by
  intro z i
  by_contra a
  have H : filled f U ∩ f '' U ⊆ f '' filled f U := by
    rintro _ ⟨m,x,b,rfl⟩
    exact ⟨x,return_back b m,rfl⟩
  obtain ⟨w,m,n,j⟩ := s _ _ (o _ u) (k.image t).isClosed.isOpen_compl
    (fun _ _ ↦ or_iff_not_imp_right.mpr fun y ↦
      image_mono (show filled f U ⊆ U from fun _ h ↦ h 0) (not_not.mp y))
    ⟨f z,return_step i,_,i 0,rfl⟩ ⟨z,i,a⟩
  exact j (H ⟨m,n⟩)

public lemma inward (t : Continuous f) (s : IsOpen U) (i : InjOn f U)
    (l : AnalyticOnNhd ℂ f U) (a : IsCompact (closure W)) (c : closure W ⊆ f '' U)
    (v : closure W ⊆ U) (x : filled f U ⊆ W) (p : IsOpen W) :
    ∃ n : ℕ, 0 < n ∧ ∃ B, IsCompact B ∧ B ⊆ f '' U ∧ filled f U ⊆ interior B ∧
      MapsTo (invFunOn f U) B B ∧ MapsTo ((invFunOn f U)^[n]) B (interior B) := by
  let g := invFunOn f U
  have h : ContinuousOn g (closure W) := by
    intro z q
    obtain ⟨w,m,rfl⟩ := c q
    exact (inverse_analytic s i m (l w m)).continuousAt.continuousWithinAt
  obtain ⟨n,d,r⟩ := backward_step (a.image_of_continuousOn h) t isClosed_closure (by
    rintro _ ⟨z,j,rfl⟩ y
    have G : f (g z) ∈ filled f U := fun k ↦ v (y k)
    exact interior_maximal subset_closure p (x (return_back (invFunOn_pos (c j)).1 G)))
  let B := stay f (closure W) n
  have b : B ⊆ closure W := fun _ w ↦ w 0 d
  have e : stay f (interior (closure W)) n ⊆ interior B :=
    interior_maximal (fun _ v _ l ↦ interior_subset (v _ l)) (stay_open t isOpen_interior _)
  have y : MapsTo g B B := by
    intro z q
    have k : f (g z) = z := (invFunOn_pos (c (b q))).2
    rintro (_|i) l
    · exact interior_subset (r (g z) ⟨z,b q,rfl⟩ (by rwa [k]))
    rw [iterate_succ_apply,k]
    exact q _ (by omega)
  have j (z) (q : z ∈ B) (l : ℕ) : g^[l] z ∈ stay f (interior (closure W)) l := by
    induction l with
    | zero => exact fun _ t ↦ (Nat.not_lt_zero _ t).elim
    | succ l ih =>
      have J := y.iterate l q
      have k : f (g (g^[l] z)) = g^[l] z := (invFunOn_pos (c (b J))).2
      rw [stay_succ,iterate_succ_apply']
      exact ⟨r _ ⟨_,b J,rfl⟩ (by rwa [k]),show f (g (g^[l] z)) ∈ stay f (interior (closure W)) l
        by rwa [k]⟩
  exact ⟨n,d,B,a.of_isClosed_subset (stay_closed t isClosed_closure _) b,b.trans c,
    fun _ q ↦ e fun i _ ↦ interior_maximal subset_closure p (x (repeat_filled q i)),y,fun _ q ↦ e (j _ q n)⟩

end
end MandelbrotArea.Periods.Renorm.Envelope
