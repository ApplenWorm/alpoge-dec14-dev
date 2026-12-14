import Mathlib
import P.M18978
import P.M27417

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w295766

noncomputable section

open w733392.w556726.U in
theorem w507333 (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) :
    (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem w629784 (L : PeriodPair) (m n : ℤ) (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) :
    m = 0 ∧ n = 0 := by
  have hi := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (n : ℝ) (by
    simp only [Complex.real_smul, Complex.ofReal_intCast]; exact h)
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

theorem w527776 (L : PeriodPair) (p : ℕ) (hp : 0 < p) (x y : ℤ)
    (h : ((x : ℂ) * L.ω₁ + (y : ℂ) * L.ω₂) / p ∈ L.lattice) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  obtain ⟨c, e, he⟩ := PeriodPair.mem_lattice.mp h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : ((x - p * c : ℤ) : ℂ) * L.ω₁ + ((y - p * e : ℤ) : ℂ) * L.ω₂ = 0 := by
    rw [eq_div_iff hp0] at he
    push_cast
    linear_combination -he
  obtain ⟨h3, h4⟩ := w629784 L _ _ h2
  exact ⟨⟨c, by linarith⟩, ⟨e, by linarith⟩⟩

theorem w522875 (L M : PeriodPair) (v : ℂ) (hM : w099071.G.w498123 L M v) (p : ℕ) (hp : p.Prime)
    (hsub : ∀ z ∈ L.lattice, z / p ∈ M.lattice) : False := by
  have hp0 := hp.pos
  obtain ⟨a, ha⟩ := (hM _).1 (hsub _ L.ω₁_mem_lattice)
  obtain ⟨b, hb⟩ := (hM _).1 (hsub _ L.ω₂_mem_lattice)
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro h; have := Int.eq_one_of_dvd_one (by positivity) h; norm_cast at this; exact hp.one_lt.ne' this
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have : (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      simpa using ha
    exact hp1 (w527776 L p hp0 1 0 this).1
  have hg : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr (by tauto)
  set g : ℤ := (Int.gcd a b : ℤ) with w799495
  have hga : a = g * (a / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
  have hgb : b = g * (b / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
  have hcop : Int.gcd (a / g) (b / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a0 := a / g
  set w277002 := b / g
  have hz := L.lattice.sub_mem (w507333 L w277002 ha) (w507333 L a0 hb)
  have hz' : ((w277002 : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
    have e : (w277002 : ℂ) * (L.ω₁ / p - (a : ℂ) * v) - (a0 : ℂ) * (L.ω₂ / p - (b : ℂ) * v) =
        ((w277002 : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p := by
      rw [hga, hgb]; push_cast; ring
    rw [← e]; exact hz
  obtain ⟨h1, h2⟩ := w527776 L p hp0 _ _ hz'
  have h3 := Int.dvd_gcd (dvd_neg.mp h2) h1
  rw [hcop] at h3
  exact hp1 (by exact_mod_cast h3)

theorem w030762 (L : PeriodPair) (m l : ℂ) (h : m = l) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (w733392.w651222 m).toAffine.Point) h) (w099071.G.w474454 L m z) =
      w099071.G.w474454 L l z := by
  subst h; rfl

theorem w004844 (l : ℂ) (L : PeriodPair) (w117693 : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l) (k : ℤ)
    (z : ℂ) : w099071.G.w474454 L l ((k : ℂ) * z) = k • w099071.G.w474454 L l z := by
  obtain ⟨w081924, -, -⟩ := w733392.w556726.w772494.w317708 l L w117693
  have := map_zsmul (w733392.w556726.w772494.w447192 l L w081924) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem w638713 (L M : PeriodPair) (v : ℂ) (hM : w099071.G.w498123 L M v) (c : ℤ) (hc : c ≠ 0)
    (hsub : ∀ z ∈ L.lattice, z / c ∈ M.lattice) : c.natAbs = 1 := by
  by_contra w713276
  set p := c.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime w713276
  obtain ⟨q, hq⟩ := Nat.minFac_dvd c.natAbs
  refine w522875 L M v hM p hp fun z hz => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (c : ℂ) = (k : ℂ) * p := by
    rcases Int.natAbs_eq c with h | h
    · exact ⟨q, by rw [h, hq]; push_cast; ring⟩
    · exact ⟨-q, by rw [h, hq]; push_cast; ring⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have w532320 : (k : ℂ) ≠ 0 := by rintro h; rw [h, zero_mul] at hk; exact hc' hk
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have e2 : z / p = (k : ℂ) * (z / c) := by
    rw [hk]; field_simp
  rw [e2]
  exact w507333 M _ (hsub z hz)

theorem w775686 (w026351 : w099071.G.w850929) : w099071.G.w535063 := by
  intro F l hl L w117693 w458211 w N hN w226332 L' hL' w123259 σ hF
  have hs : σ l = l := hF l hl
  have w924067 : w733392.w556726.w069397 L (w733392.v150566 (σ l)) = w733392.f (σ l) := by rw [hs]; exact w117693
  obtain ⟨-, w441061, -⟩ := w733392.w556726.w772494.w317708 l L w117693
  obtain ⟨-, w500400, w787757⟩ := w733392.w556726.w772494.w317708 (σ l) L w924067
  set P := w099071.G.w474454 L l w with w799076
  obtain ⟨w'', hw''⟩ : ∃ w'', w099071.G.w474454 L (σ l) w'' = w099071.G.w454910 σ l P := w787757 _
  have w003307 : (N : ℤ) • P = 0 := by
    rw [w799076, ← w004844 l L w117693]
    exact (w441061 _).2 (by exact_mod_cast w226332)
  have w448055 : (N : ℂ) * w'' ∈ L.lattice := by
    have e := w004844 (σ l) L w924067 N w''
    rw [hw'', ← map_zsmul, w003307, map_zero] at e
    exact_mod_cast (w500400 _).1 e
  obtain ⟨L'', w382636⟩ := w733392.w556726.w689455.w849066 L w'' N hN w448055
  obtain ⟨hg2, hg3⟩ := w026351 σ l L L w117693 w924067 w N hN w226332 L' hL' w'' hw'' L'' w382636
  have hj : w099071.P.w289135 L'' = w099071.P.w289135 L' := by
    have : w099071.P.w289135 L'' = σ (w099071.P.w289135 L') := by
      unfold w099071.P.w289135; rw [hg2, hg3]; simp [map_div₀, map_sub, map_mul, map_pow, map_ofNat]
    rw [this, hF _ w123259]
  obtain ⟨s, hs0, hsL⟩ := w099071.J.w714718.2.2 L' L'' hj.symm
  have hmem : ∀ z, z ∈ L''.lattice ↔ ∃ z' ∈ L'.lattice, s * z' = z := by
    intro z
    have := congrArg (fun S : Set ℂ => z ∈ S) hsL
    simpa using this
  have w734074 : ∀ z ∈ L.lattice, z ∈ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have w549866 : ∀ z ∈ L.lattice, z ∈ L''.lattice := fun z hz => (w382636 z).2 ⟨0, by simpa using hz⟩
  have w438242 : ∀ z ∈ L''.lattice, (N : ℂ) * z ∈ L.lattice := by
    intro z hz
    obtain ⟨k, hk⟩ := (w382636 z).1 hz
    have e : (N : ℂ) * z = ((N : ℤ) : ℂ) * (z - k * w'') + (k : ℂ) * ((N : ℂ) * w'') := by
      push_cast; ring
    rw [e]
    exact L.lattice.add_mem (w507333 L _ hk) (w507333 L _ w448055)
  obtain ⟨n, hn⟩ := w458211 ((N : ℂ) * s) (fun z hz => by
    rw [mul_assoc]
    exact w438242 _ ((hmem _).2 ⟨z, w734074 z hz, rfl⟩))
  have w595136 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have w143865 : n ≠ 0 := by
    rintro rfl; rw [Int.cast_zero] at hn; exact hs0 ((mul_eq_zero.mp hn).resolve_left w595136)
  have hg : 0 < Int.gcd n N := Int.gcd_pos_iff.mpr (Or.inl w143865)
  set g : ℤ := (Int.gcd n N : ℤ)
  have hga : n = g * (n / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left n N)).symm
  have hgb : (N : ℤ) = g * ((N : ℤ) / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right n N)).symm
  have hcop : Int.gcd (n / g) ((N : ℤ) / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a := n / g
  set b := (N : ℤ) / g
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have w101753 : g ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast w101753
  have ha0 : a ≠ 0 := by rintro h; rw [h, mul_zero] at hga; exact w143865 hga
  have w055743 : b ≠ 0 := by rintro h; rw [h, mul_zero] at hgb; exact hN.ne' (by exact_mod_cast hgb)
  have w485610 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have w021028 : (b : ℂ) ≠ 0 := by exact_mod_cast w055743
  have hsab : s = (a : ℂ) / b := by
    have e1 : (N : ℂ) * s = (g : ℂ) * a := by rw [hn]; exact_mod_cast hga
    have e2 : (N : ℂ) = (g : ℂ) * b := by exact_mod_cast hgb
    rw [e2, mul_assoc] at e1
    have w694113 := mul_left_cancel₀ hg0 e1
    rw [eq_div_iff w021028]
    linear_combination w694113
  have huv' : (u : ℂ) * a + (v : ℂ) * b = 1 := by exact_mod_cast huv
  have hA : (a.natAbs) = 1 := by
    refine w638713 L L' w hL' a ha0 fun z hz => ?_
    obtain ⟨z', hz', w808970⟩ := (hmem z).1 (w549866 z hz)
    have hz2 : z = (a : ℂ) * z' / b := by rw [← w808970, hsab]; ring
    have h1 : (a : ℂ) * z' / b / a = z' / b := by field_simp
    have e : z / a = (u : ℂ) * z + (v : ℂ) * z' := by
      calc z / a = z' / b := by rw [hz2, h1]
        _ = z' / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (u : ℂ) * ((a : ℂ) * z' / b) + (v : ℂ) * z' := by
          rw [mul_add]; congr 1
          · ring
          · field_simp
        _ = (u : ℂ) * z + (v : ℂ) * z' := by rw [← hz2]
    rw [e]
    exact L'.lattice.add_mem (w507333 L' u (w734074 z hz)) (w507333 L' v hz')
  have hB : (b.natAbs) = 1 := by
    refine w638713 L L'' w'' w382636 b w055743 fun z hz => ?_
    have w240261 : s * z ∈ L''.lattice := (hmem _).2 ⟨z, w734074 z hz, rfl⟩
    have e : z / b = (v : ℂ) * z + (u : ℂ) * (s * z) := by
      calc z / b = z / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (v : ℂ) * z + (u : ℂ) * (s * z) := by
          rw [hsab, mul_add, add_comm]; congr 1
          · field_simp
          · ring
    rw [e]
    exact L''.lattice.add_mem (w507333 L'' v (w549866 z hz)) (w507333 L'' u w240261)
  have w057863 : w'' ∈ L''.lattice := (w382636 w'').2 ⟨1, by simp⟩
  obtain ⟨z', hz', w808970⟩ := (hmem _).1 w057863
  have w722051 : w'' ∈ L'.lattice := by
    have hs1 : s = 1 ∨ s = -1 := by
      rw [hsab]
      rcases Int.natAbs_eq_iff.mp hA with h1 | h1 <;> rcases Int.natAbs_eq_iff.mp hB with h2 | h2 <;>
        simp [h1, h2]
    rcases hs1 with h | h
    · rw [← w808970, h, one_mul]; exact hz'
    · rw [← w808970, h, neg_one_mul]; exact L'.lattice.neg_mem hz'
  obtain ⟨k, hk⟩ := (hL' w'').1 w722051
  have hfix : w099071.G.w199170 σ l hs P = w099071.G.w474454 L l w'' := by
    show cast _ (w099071.G.w454910 σ l P) = _
    rw [← hw'']
    exact w030762 L (σ l) l hs w''
  rw [hfix]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
  obtain ⟨w081924, -, -⟩ := w733392.w556726.w772494.w317708 l L w117693
  have e : w'' = (k : ℂ) * w + (w'' - k * w) := by ring
  rw [e]
  show _ = w733392.w556726.U.w582343 L (w733392.v150566 l) (w733392.w651222 l) ((k : ℂ) * w + (w'' - k * w))
  rw [w081924, (w441061 _).2 hk, add_zero]
  exact (w004844 l L w117693 k w).symm

end

end w099071.G.w295766

namespace w099071.G

theorem w985286 (h : w979360) : w535063 := w295766.w775686 h.1

end w099071.G
