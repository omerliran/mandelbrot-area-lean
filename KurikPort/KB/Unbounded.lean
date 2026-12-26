module

public import KB.Records
public import KB.Transfer
public import KB.Tower

/-!
# Weak periodic orbits at unbounded satellite returns

Use the parameter estimates of Kurik et al. to find periodic points on
the straightened tail, then transfer the upper multiplier bound through
one fixed hybrid conjugacy in the dynamical plane.
-/

public section

open Set MLC

namespace MandelbrotArea.Kurik

local notation "𝕋" => Tn.TT Tn.dht

/-- The charts and record estimates apply to the very same tuning data. -/
theorem pure_satellite_weak {b : MLC.M} {l : ℕ → (𝕋).P}
    (hit : (𝕋).Itin b l) (hsat : ∀ n, (𝕋).satellite (l n))
    (hu : ∀ B, ∃ n, B < (𝕋).period (l n)) :
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℂ), 0 < n ∧ (f b)^[n] z = z ∧
      ‖deriv (f b)^[n] z‖ < 1 + ε := by
  have S := Tn.sys Tn.dht
  have E := Fbr.base
  have G := Tn.good_of Tn.dht TnI.tuneRay
  obtain ⟨A, B⟩ := small_tuning G.small G.card G.tuning S.ne_quarter S.ne_card
  have F := NoSize.sizeFacts_of S.ne_quarter E.charts Gehr.hybHol Btt.rays G.sat B A
  let : (𝕋).Quarter := ⟨S.ne_quarter⟩
  have L := ParamFacts.satLink E.sat Gehr.hybHol Btt.rays G.sat F
  obtain ⟨r, hr, hA⟩ := exists_rootExt E.riemann E.sat
  obtain ⟨κ, hκ, εF, _, _, charts⟩ := SatFam.exists_charts E.sat.unif E.sat.unif'
    E.sat.gaussBonnet E.sat.schottky E.sat.leauFatou E.sat.charts hr hA
  obtain ⟨ψ, V, _, hW, hR⟩ := charts L
  obtain ⟨rot, θ, C, p₀, hθ, _, hrec⟩ := Ck.out.record
  exact cycles_of_records F hκ hW hR hθ hrec hit hsat hu

/-- A single nonempty prefix costs a fixed distortion. The bound on the
straightened side can be made as small as needed after fixing the prefix. -/
theorem shifted_satellite_weak {c : MLC.M} {l : ℕ → (𝕋).P} {k : ℕ}
    (hit : (𝕋).Itin c l) (hk : 0 < k)
    (hsat : ∀ j, (𝕋).satellite (l (k+j)))
    (hu : ∀ B, ∃ j, B < (𝕋).period (l (k+j))) :
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℂ), 0 < n ∧ (f c)^[n] z = z ∧
      ‖deriv (f c)^[n] z‖ < 1 + ε := by
  obtain ⟨b, hb, hb'⟩ := Wr.shift k hit
  have weak := pure_satellite_weak hb' hsat hu
  have S := Tn.sys Tn.dht
  have hq : (b : ℂ) ≠ 1 / 4 := by
    obtain ⟨u, hu'⟩ := hb' 1
    exact fun e => S.ne_quarter (l (k+0)) u
      ((congrArg Subtype.val hu').trans e)
  obtain ⟨w, i, hw⟩ : ∃ w i, (𝕋).pre l k = w ++ [i] := by
    have hn : (𝕋).pre l k ≠ [] := by
      intro he
      have hm := (𝕋).pre_length l k
      rw [he, List.length_nil] at hm
      exact hk.ne hm
    exact ⟨_, _, (List.dropLast_append_getLast hn).symm⟩
  obtain ⟨U, V, N, h, β, D, _⟩ := S.hdat Tn.dht w i (y := b) (.inl hq)
  rw [hw] at hb
  rw [hb] at D
  exact transfer_weak (Annul.wordPeriod_pos _) D weak

/-- For consecutive satellite contacts with unbounded ratios there are
arbitrarily weak repelling cycles at the original parameter. -/
theorem unbounded_contact_cycles {c : MLC.M} {Q : ℕ → ℕ}
    (hQ : StrictMono Q) (hrep : Fib.AllRep c)
    (hmem : ∀ j, Q j ∈ renPeriods c)
    (htouch : ∀ j, ∃ x ∈ Tun.Kn c (Q (j+1)), (f c)^[Q j] x = x)
    (hun : ∀ B : ℕ, ∃ j, B * Q j < Q (j+1)) :
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℂ), 0 < n ∧ (f c)^[n] z = z ∧
      1 < ‖deriv (f c)^[n] z‖ ∧ ‖deriv (f c)^[n] z‖ < 1 + ε := by
  obtain ⟨l, k, hk, hit, he, hs⟩ := satellite_itinerary hQ hrep hmem htouch
  have hu : ∀ B, ∃ j, B < (𝕋).period (l (k+j)) := by
    intro B
    obtain ⟨j, hj⟩ := hun B
    rw [← he j, ← he (j+1), ← Nat.add_assoc, TuningData.lvlPeriod_succ,
      Nat.mul_comm B] at hj
    exact ⟨j, Nat.lt_of_mul_lt_mul_left hj⟩
  intro ε hε
  obtain ⟨n,z,hn,hz,h⟩ := shifted_satellite_weak hit hk hs hu ε hε
  exact ⟨n,z,hn,hz,hrep n hn z hz,h⟩

end MandelbrotArea.Kurik
