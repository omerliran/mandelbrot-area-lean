module

public import MandelbrotArea.FatouConstant
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A critical Fatou component has no return if all cycles repel
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

public lemma no_hit (u : Repelling c) (i : ℕ) : point c c i ≠ 0 := by
  intro t
  have e : point c 0 (i+1) = 0 := by
    rw [point,zero_start,critical_eq]
    exact t
  have d : mulAt c 0 (i+1) = 0 := by
    rw [NeutralCycle.weight_add]
    simp [mulAt,orbit]
  have v : 1 < ‖mulAt c 0 (i+1)‖ := u _ (Nat.succ_pos _) 0 ((state _ _ _).1.trans e)
  exact (by norm_num : ¬(1:ℝ) < 0) (by simpa only [d,norm_zero] using v)

/-- A returning connected piece would generate a periodic limiting
value at times whose future expansion is at most two. -/
public theorem no_return (a : c ∈ M) (u : Repelling c)
    (o : IsOpen U) (b : IsPreconnected U) (p : c ∈ U) (s : U ⊆ interior (body c))
    (d : 0 < q) (w : ∀ i, (quad c)^[q*i] c ∈ U) : False := by
  obtain ⟨B,r⟩ := interior_bound (s p)
  have j (i : ℕ) := Expansion.positive (no_hit u) (q*i)
  choose T v k using maxima j (fun i ↦ r (q*i))
  let L := Ultrafilter.of (atTop : Filter ℕ)
  let N := fun i ↦ q*T i
  have t : Tendsto N (L : Filter ℕ) atTop := by
    refine (tendsto_atTop_mono (f:=id) (fun i ↦ (v i).trans
      (Nat.le_mul_of_pos_left _ d)) tendsto_id).mono_left (Ultrafilter.of_le _)
  obtain ⟨y,e,m⟩ := periodic_limit a o b p s t (fun i ↦ w (T i)) (w 1)
  rw [mul_one] at e
  have l : 1 < ‖mulAt c y q‖ := u q d y ((state _ _ _).1.trans e)
  obtain ⟨h,g⟩ := pow_unbounded_of_one_lt 2 l
  have x := ((weight_continuous (q*h)).norm.tendsto (c,y)).comp
    (tendsto_const_nhds.prodMk_nhds m)
  rw [← norm_pow,← NeutralCycle.weight_pow e] at g
  obtain ⟨i,y₀⟩ := (x.eventually_const_lt g).exists
  have z := k i h
  rw [Nat.mul_add,NeutralCycle.weight_add,norm_mul] at z
  exact y₀.not_ge (le_of_mul_le_mul_right z (j (T i)))

/-- The positive critical orbit cannot return to the component of
the critical value in the bounded-orbit interior. -/
public theorem no_piece (a : c ∈ M) (u : Repelling c) (p : c ∈ interior (body c)) (d : 0 < q) :
    point c c q ∉ connectedComponentIn (interior (body c)) c := by
  intro v
  let U := connectedComponentIn (interior (body c)) c
  have g : IsPreconnected U := isPreconnected_connectedComponentIn
  have s : U ⊆ interior (body c) := connectedComponentIn_subset _ _
  have h : c ∈ U := mem_connectedComponentIn p
  have m : MapsTo ((quad c)^[q]) U U := by
    apply image_subset_iff.mp
    change (quad c)^[q] '' U ⊆ connectedComponentIn (interior (body c)) c
    rw [connectedComponentIn_eq v]
    refine (g.image _ (cont_point c q).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ h) ?_
    exact image_subset_iff.mpr fun _ t ↦ interior_forward (s t) q
  apply no_return a u isOpen_interior.connectedComponentIn g h s d
  intro i
  rw [iterate_mul]
  exact (m.iterate i) h

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
