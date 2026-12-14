import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M45720

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private noncomputable def w361913 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) x)

private theorem w341299 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : w361913 v (x * y) = w361913 v x + w361913 v y := by
  unfold w361913
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul K v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]

private theorem w997085 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ≠ 0) : w361913 v (algebraMap (𝓞 K) K r) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors : ℤ) := by
  unfold w361913
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v (by simpa using hr)]

private theorem w635020 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ∉ v.asIdeal) : w361913 v (algebraMap (𝓞 K) K r) = 0 := by
  have hr0 : r ≠ 0 := fun h => hr (h ▸ v.asIdeal.zero_mem)
  rw [w997085 v hr0, Nat.cast_eq_zero]
  by_contra h
  have hs : Ideal.span {r} ≠ 0 := by simpa using hr0
  have := (Associates.count_ne_zero_iff_dvd hs v.irreducible).1 h
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at this
  exact hr this

private theorem w683451 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (J : Ideal (𝓞 M))
    (w513829 : J ≠ ⊥) : ∃ m : ℕ, FractionalIdeal.count K v
      ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ J ≤ Q) := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl w513829
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    subst hx
    refine ⟨0, ?_, fun h => absurd rfl h⟩
    rw [Ideal.relNorm_top, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
    simp
  | h₃ a p ha hp ih =>
    obtain ⟨m, hm, w710219⟩ := ih ha
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpr : p.IsPrime := (Ideal.prime_iff_isPrime hp0).1 hp
    have w527694 : p.IsMaximal := hpr.isMaximal hp0
    have : p.LiesOver (p.under (𝓞 K)) := ⟨rfl⟩
    have hu0 : p.under (𝓞 K) ≠ ⊥ := by
      intro h
      have : p.LiesOver (⊥ : Ideal (𝓞 K)) := ⟨h.symm⟩
      exact hp0 (Ideal.eq_bot_of_liesOver_bot (𝓞 K) p)
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p.under (𝓞 K), inferInstance, hu0⟩
    have hrel : Ideal.relNorm (𝓞 K) p = w.asIdeal ^ p.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal p (p.under (𝓞 K))
    have hne1 : ((Ideal.relNorm (𝓞 K) p : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hp0
    have hne2 : ((Ideal.relNorm (𝓞 K) a : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact ha
    rw [map_mul, FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm,
      hrel, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]
    classical
    rw [FractionalIdeal.count_maximal K v w]
    by_cases hw : w = v
    · have : p.LiesOver v.asIdeal := ⟨by rw [← hw]⟩
      have hf : v.asIdeal.inertiaDegIn (𝓞 M) = p.inertiaDeg (𝓞 K) :=
        Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal p Gal(M/K)
      refine ⟨m + 1, ?_, fun _ => ⟨p, w527694, inferInstance, Ideal.mul_le_left⟩⟩
      simp only [hw, ↓reduceIte]
      rw [hf]
      push_cast
      ring
    · refine ⟨m, ?_, fun h => ?_⟩
      · simp [hw]
      · obtain ⟨Q, hQ, w715335, w468052⟩ := w710219 h
        exact ⟨Q, hQ, w715335, le_trans Ideal.mul_le_right w468052⟩

private theorem w731285 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℤ) :
    w361913 v ((x ^ n : Kˣ) : K) = n * w361913 v (x : K) := by
  unfold w361913
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_pow, FractionalIdeal.count_pow]
  | negSucc n =>
    rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_inv, ← FractionalIdeal.spanSingleton_pow,
      FractionalIdeal.count_inv, FractionalIdeal.count_pow, Int.negSucc_eq]
    push_cast
    ring

private theorem w982101 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 M}
    (hr : r ≠ 0) : ∃ m : ℕ,
      w361913 v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ r ∈ Q) := by
  unfold w361913
  rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton]
  obtain ⟨m, hm, hQ⟩ := w683451 (M := M) v (Ideal.span {r}) (by simpa using hr)
  refine ⟨m, hm, fun h => ?_⟩
  obtain ⟨Q, h1, h2, h3⟩ := hQ h
  exact ⟨Q, h1, h2, (Ideal.span_singleton_le_iff_mem Q).1 h3⟩

omit [IsGalois K M] in
private theorem w064934 (r : 𝓞 M) :
    Algebra.norm K (algebraMap (𝓞 M) M r) =
      algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r) :=
  (Algebra.algebraMap_intNorm (L := M) r).symm

private theorem w854951 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (y : Mˣ) :
    ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣ w361913 v (Algebra.norm K (y : M)) := by
  obtain ⟨x, z, hz, hxz⟩ := IsFractionRing.div_surjective (𝓞 M) (y : M)
  have w333658 : z ≠ 0 := nonZeroDivisors.ne_zero hz
  have w926280 : algebraMap (𝓞 M) M z ≠ 0 := by simpa using w333658
  have w586673 : (y : M) * algebraMap (𝓞 M) M z = algebraMap (𝓞 M) M x := by
    rw [← hxz]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at w586673
    exact mul_ne_zero y.ne_zero w926280 w586673
  have hN := congrArg (Algebra.norm K) w586673
  rw [map_mul, w064934, w064934] at hN
  have hc := w341299 v (x := Algebra.norm K (y : M))
    (y := algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) z))
    (Algebra.norm_ne_zero_iff.2 y.ne_zero)
    (by rw [← w064934]; exact Algebra.norm_ne_zero_iff.2 w926280)
  rw [hN] at hc
  obtain ⟨m1, hm1, -⟩ := w982101 (M := M) v hx0
  obtain ⟨w066881, w304552, -⟩ := w982101 (M := M) v w333658
  rw [hm1, w304552] at hc
  exact ⟨m1 - w066881, by linarith⟩

private theorem w038061 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (hb : w361913 v (b : K) = 0) : b ∈ w186004 K v.asIdeal 0 := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (b : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have w275887 : algebraMap (𝓞 K) K y ≠ 0 := by simpa using hy0
  have w261543 : (b : K) * algebraMap (𝓞 K) K y = algebraMap (𝓞 K) K x := by
    rw [← hxy]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at w261543
    exact mul_ne_zero b.ne_zero w275887 w261543
  have hc := w341299 v b.ne_zero w275887
  rw [w261543, hb, zero_add, w997085 v hx0, w997085 v hy0, Nat.cast_inj] at hc
  have w107972 : v.valuation K (b : K) = 1 := by
    have h1 := congrArg (v.valuation K) w261543
    rw [map_mul, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg hx0,
      v.intValuation_if_neg hy0, hc] at h1
    exact (mul_eq_right₀ (by simp)).1 h1
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (b : K) w107972.le
  have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
  have hn : n ∉ v.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K), ← hnd, map_mul,
      w107972, one_mul, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact hd
  exact (w306059 v.asIdeal 0 b).2 ⟨n, d, hn, hd, hnd, by simp⟩


theorem w093867 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    a ∈ w186004 K v.asIdeal 0 ⊔ w736621 K M ↔
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (a : K)) := by
  classical
  have hvm : v.asIdeal.IsMaximal := v.isMaximal
  constructor
  · intro h
    obtain ⟨x, hx, z, hz, rfl⟩ := Subgroup.mem_sup.1 h
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨r, s, hr, hs, hrs, -⟩ := (w306059 v.asIdeal 0 x).1 hx
    have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ v.asIdeal.zero_mem)
    have hsK : algebraMap (𝓞 K) K s ≠ 0 := by simpa using hs0
    have hx0 : w361913 v (x : K) = 0 := by
      have := w341299 v x.ne_zero hsK
      rw [hrs, w635020 v hr, w635020 v hs] at this
      linarith
    have hN : (Units.map (Algebra.norm K : M →* K) y : K) = Algebra.norm K (y : M) := rfl
    change _ ∣ w361913 v ((x * Units.map (Algebra.norm K : M →* K) y : Kˣ) : K)
    rw [Units.val_mul, w341299 v x.ne_zero (Units.ne_zero _), hx0, zero_add, hN]
    exact w854951 v y
  · rintro ⟨j, hj⟩
    change w361913 v (a : K) = _ at hj
    obtain ⟨Q, w544475, w715335⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) v.asIdeal
    have w307765 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
    have w146387 : Q ≠ ⊤ := w544475.ne_top
    obtain ⟨π, w237831, w790510⟩ := Ideal.exists_mem_pow_notMem_pow_succ Q w307765 w146387 1
    rw [pow_one] at w237831
    let S : Finset (Ideal (𝓞 M)) := (v.asIdeal.primesOver (𝓞 M)).toFinset
    have hSp : ∀ P ∈ S, P.IsPrime ∧ P.LiesOver v.asIdeal := fun P hP =>
      (Set.mem_toFinset (s := v.asIdeal.primesOver (𝓞 M))).1 hP
    have w403273 : Q ∈ S := by
      simp only [S, Set.mem_toFinset]
      exact ⟨w544475.isPrime, w715335⟩
    obtain ⟨α, hα⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id
      (fun P => if P = Q then 2 else 1)
      (fun P hP => by
        obtain ⟨h1, h2⟩ := hSp P hP
        exact (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P)).2 h1)
      (fun i _ j _ h => h) (fun P => if P.1 = Q then π else 1)
    have w433294 : α - π ∈ Q ^ 2 := by simpa using hα Q w403273
    have w420744 : α ∈ Q := by
      have := Ideal.pow_le_self two_ne_zero w433294
      simpa using Q.add_mem this w237831
    have w909571 : α ∉ Q ^ 2 := by
      intro h
      apply w790510
      simpa using (Q ^ 2).sub_mem h w433294
    have w688398 : ∀ P ∈ S, P ≠ Q → α ∉ P := by
      intro P hP hPQ h
      have h1 : α - 1 ∈ P := by simpa [hPQ] using hα P hP
      have : (1 : 𝓞 M) ∈ P := by simpa using P.sub_mem h h1
      exact (hSp P hP).1.ne_top ((Ideal.eq_top_iff_one P).2 this)
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact w909571 (Q ^ 2).zero_mem
    obtain ⟨J, w513829⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem Q).2 w420744)
    have w632629 : J ≠ ⊥ := by
      rintro rfl
      rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at w513829
      exact hα0 w513829
    obtain ⟨m, hm, w710219⟩ := w683451 (M := M) v J w632629
    have hm0 : m = 0 := by
      by_contra w713276
      obtain ⟨Q', w369679, w284997, w936392⟩ := w710219 w713276
      have w675936 : Q' ∈ S := by
        simp only [S, Set.mem_toFinset]
        exact ⟨w369679.isPrime, w284997⟩
      by_cases w038899 : Q' = Q
      · subst w038899
        apply w909571
        have : Ideal.span {α} ≤ Q' ^ 2 := by
          rw [w513829, pow_two]; exact Ideal.mul_mono_right w936392
        exact (Ideal.span_singleton_le_iff_mem _).1 this
      · apply w688398 Q' w675936 w038899
        have : Ideal.span {α} ≤ Q' := by
          rw [w513829]; exact le_trans Ideal.mul_le_right w936392
        exact (Ideal.span_singleton_le_iff_mem _).1 this
    have hf : v.asIdeal.inertiaDegIn (𝓞 M) = Q.inertiaDeg (𝓞 K) :=
      Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(M/K)
    have hrel : Ideal.relNorm (𝓞 K) Q = v.asIdeal ^ Q.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal Q v.asIdeal
    have w811571 : w361913 v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) := by
      unfold w361913
      have hne1 : ((Ideal.relNorm (𝓞 K) Q : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact w307765
      have hne2 : ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact w632629
      rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton, w513829, map_mul,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm, hm0, hrel,
        FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, FractionalIdeal.count_self, hf]
      simp
    have w860583 : algebraMap (𝓞 M) M α ≠ 0 := by simpa using hα0
    let u : Mˣ := Units.mk0 (algebraMap (𝓞 M) M α) w860583
    let nu : Kˣ := Units.map (Algebra.norm K : M →* K) u
    have w247376 : (nu : K) = algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α) :=
      w064934 α
    have w732694 : nu ∈ w736621 K M := ⟨u, rfl⟩
    let b : Kˣ := a * (nu ^ j)⁻¹
    have hab : a = b * nu ^ j := by simp [b]
    have hb : w361913 v (b : K) = 0 := by
      have h1 := w341299 v b.ne_zero (nu ^ j).ne_zero
      rw [← Units.val_mul, ← hab, hj, w731285, w247376, w811571] at h1
      linarith
    rw [hab]
    exact Subgroup.mul_mem_sup (w038061 v b hb) (Subgroup.zpow_mem _ w732694 j)

end w836705

end w507089

end v648205
