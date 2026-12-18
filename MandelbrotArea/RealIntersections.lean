module

public import MandelbrotArea.StableGap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A point of another translate between two real points

A stable point of a translate of a little filled Julia set is interior
to that translate. The extreme real points in a closed interval with
endpoints on K must therefore be in K. A singleton intersection forces
the entire real trace in this interval into that same point.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public lemma StablePhase.pullback {c x : ℂ} {i : ℕ}
    (s : StablePhase c ((quad c)^[i] x)) : StablePhase c x := by
  induction i generalizing x with
  | zero => exact s
  | succ n ih =>
    rw [iterate_succ_apply] at s
    obtain ⟨r,b,p,k⟩ := ih s
    have a : ContinuousAt (quad c) x := by unfold quad; fun_prop
    obtain ⟨R,h,l⟩ := Metric.mem_nhds_iff.mp (inter_mem
      (ball_mem_nhds x (by norm_num : (0:ℝ) < 1)) (a.preimage_mem_nhds (ball_mem_nhds _ p)))
    refine ⟨R,max (1+‖x‖) b,h,fun z hz j ↦ ?_⟩
    have w := l hz
    cases j with
    | zero =>
      rw [iterate_zero_apply]
      exact le_max_of_le_left (by
        have d := mem_ball.mp w.1
        rw [dist_eq_norm] at d
        linarith [norm_sub_norm_le z x])
    | succ j =>
      rw [iterate_succ_apply]
      exact le_max_of_le_right (k _ w.2 j)

public lemma stable_translate {c : ℂ} {U : Set ℂ} {q i : ℕ} (op : IsOpen U)
    (k : IsCompact (filled ((quad c)^[q]) U)) {x : ℂ} (s : StablePhase c x)
    (h : x ∈ (quad c)^[i] '' filled ((quad c)^[q]) U) :
    x ∈ interior ((quad c)^[i] '' filled ((quad c)^[q]) U) := by
  obtain ⟨y,hy,rfl⟩ := h
  exact mem_interior_iff_mem_nhds.mpr ((iterate_open c i).image_mem_nhds
    (mem_interior_iff_mem_nhds.mp (stable_interior op k s.pullback hy)))

public theorem trace_between {K L : Set ℂ} {a b x : ℝ}
    (k : IsClosed L) (ha : (a:ℂ) ∈ K) (hb : (b:ℂ) ∈ K)
    (s : ∀ z ∈ Icc a b, (z:ℂ) ∈ L → (z:ℂ) ∉ K → (z:ℂ) ∈ interior L)
    (t : (K ∩ L).Subsingleton) (h : x ∈ Icc a b) (e : (x:ℂ) ∈ L) :
    (x:ℂ) ∈ K := by
  let S := Icc a b ∩ (Complex.ofReal ⁻¹' L)
  have p : IsCompact S := isCompact_Icc.inter_right (k.preimage Complex.continuous_ofReal)
  have w : x ∈ S := ⟨h,e⟩
  have r (y : ℝ) (hy : y ∈ S) (m : (y:ℂ) ∉ K) :
      ∃ l ∈ S, ∃ u ∈ S, l < y ∧ y < u := by
    have l : a < y := hy.1.1.lt_of_ne (by rintro rfl; contradiction)
    have u : y < b := hy.1.2.lt_of_ne (by rintro rfl; contradiction)
    have n : S ∈ 𝓝 y := inter_mem (Icc_mem_nhds l u)
      (Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp (s _ hy.1 hy.2 m)))
    obtain ⟨v,z,⟨i,j⟩,b⟩ := mem_nhds_iff_exists_Ioo_subset.mp n
    obtain ⟨l,o,g⟩ := exists_between i
    obtain ⟨u,f,q⟩ := exists_between j
    exact ⟨l,b ⟨o,g.trans j⟩,u,b ⟨i.trans f,q⟩,g,f⟩
  obtain ⟨l,hl,g⟩ := p.exists_isMinOn ⟨x,w⟩ continuousOn_id
  obtain ⟨u,hu,f⟩ := p.exists_isMaxOn ⟨x,w⟩ continuousOn_id
  have low : (l:ℂ) ∈ K := by
    by_contra m
    obtain ⟨z,hz,_,_,b,_⟩ := r _ hl m
    exact b.not_ge (isMinOn_iff.mp g z hz)
  have high : (u:ℂ) ∈ K := by
    by_contra m
    obtain ⟨_,_,z,hz,_,b⟩ := r _ hu m
    exact b.not_ge (isMaxOn_iff.mp f z hz)
  have eq : l = u := Complex.ofReal_injective (t ⟨low,hl.2⟩ ⟨high,hu.2⟩)
  have y : l = x := le_antisymm (isMinOn_iff.mp g x w) (by rw [eq]; exact isMaxOn_iff.mp f x w)
  exact y ▸ low

public theorem translate_between {c a b x : ℝ} {U : Set ℂ} {q i : ℕ}
    (pos : 0 < q) (op : IsOpen U) (u : IsCompact (closure U))
    (k : IsCompact (filled ((quad (c:ℂ))^[q]) U))
    (d : IsConnected (filled ((quad (c:ℂ))^[q]) U))
    (ha : (a:ℂ) ∈ filled ((quad (c:ℂ))^[q]) U) (hb : (b:ℂ) ∈ filled ((quad (c:ℂ))^[q]) U)
    (s : (filled ((quad (c:ℂ))^[q]) U ∩
      (quad (c:ℂ))^[i] '' filled ((quad (c:ℂ))^[q]) U).Subsingleton)
    (h : x ∈ Icc a b) (e : (x:ℂ) ∈ (quad (c:ℂ))^[i] '' filled ((quad (c:ℂ))^[q]) U) :
    (x:ℂ) ∈ filled ((quad (c:ℂ))^[q]) U := by
  obtain ⟨B,v⟩ := orbit_bound (c := (c:ℂ)) pos u
  have g : Continuous ((quad (c:ℂ))^[i]) := continuous_iff_continuousAt.mpr fun z ↦
    (iterate_entire _ _ _ (mem_univ _)).continuousAt
  refine trace_between (k.image g).isClosed ha hb ?_ s h e
  intro z hz m n
  exact stable_translate op k (Barrier.stable (c := c) k d.isPreconnected
    ⟨B,fun y hy ↦ v y (fun j ↦ subset_closure (hy j))⟩ ha hb hz.1 hz.2 n) m

end
end MandelbrotArea.Periods.Renorm
