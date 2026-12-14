module
public import P.M73945
public import P.M64149
public import P.M72742
public import P.M28316
public import P.M84469

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve Filter Topology Complex

private lemma w388129 (hA : w113605) (W : WeierstrassCurve ℂ)
    (L : PeriodPair) (hW : w266749 W L) (p : ℕ) [Fact p.Prime] (P : W.toAffine.Point)
    (hP : addOrderOf P = p) : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • P).xRep 0 = L.weierstrassP (w734033 L p (k • a)) - W.b₂ / 12 := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨φ, hsurj, w441061, hx⟩ := hA W L hW
  obtain ⟨z, rfl⟩ := hsurj P
  have hpz : (p : ℂ) * z ∈ L.lattice := by
    refine (w441061 _).1 ?_
    rw [← nsmul_eq_mul, map_nsmul, ← hP]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hpz
  have hz : z = ((m : ℂ) * L.ω₁ + n * L.ω₂) / p := by
    rw [hmn]; field_simp
  set a : Fin 2 → ZMod p := ![(m : ZMod p), (n : ZMod p)] with w112074
  have hdiff : ∀ k : ℕ, (k : ℂ) * z - w734033 L p (k • a) ∈ L.lattice := by
    intro k
    refine PeriodPair.mem_lattice.2 ⟨(k * m) / p, (k * n) / p, ?_⟩
    have h0 : (((k • a) 0).val : ℤ) = (k * m) % p := by
      have : (k • a) 0 = (((k * m : ℤ)) : ZMod p) := by
        simp [w112074, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have h1 : (((k • a) 1).val : ℤ) = (k * n) % p := by
      have : (k • a) 1 = (((k * n : ℤ)) : ZMod p) := by
        simp [w112074, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have e0 : ((k : ℤ) * m) % (p : ℤ) + p * ((k * m) / p) = k * m := by rw [Int.emod_def]; ring
    have e1 : ((k : ℤ) * n) % (p : ℤ) + p * ((k * n) / p) = k * n := by rw [Int.emod_def]; ring
    have w918091 : (((k • a) 0).val : ℂ) = (((k * m) % p : ℤ) : ℂ) := by exact_mod_cast h0
    have w860464 : (((k • a) 1).val : ℂ) = (((k * n) % p : ℤ) : ℂ) := by exact_mod_cast h1
    have w235375 : (((k * m) % p : ℤ) : ℂ) = k * m - p * (((k * m) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e0
      push_cast at this ⊢
      linear_combination this
    have w791086 : (((k * n) % p : ℤ) : ℂ) = k * n - p * (((k * n) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e1
      push_cast at this ⊢
      linear_combination this
    rw [w734033, w918091, w860464, w235375, w791086, hz]
    field_simp
    ring
  have hpa : a ≠ 0 := by
    intro h0
    have hm : (p : ℤ) ∣ m := by
      have : (m : ZMod p) = 0 := by simpa [w112074] using congrFun h0 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 this
    have hn : (p : ℤ) ∣ n := by
      have : (n : ZMod p) = 0 := by simpa [w112074] using congrFun h0 1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 this
    have w811480 : z ∈ L.lattice := by
      rw [hz]; exact (w144425 L hp.pos m n).2 ⟨hm, hn⟩
    have w918091 : φ z = 0 := (w441061 z).2 w811480
    rw [w918091, addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  refine ⟨a, hpa, fun k hk ↦ ?_⟩
  have hka : k • a ≠ 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    exact smul_ne_zero hk hpa
  have hdn := w724115 L hka
  have w881811 : (k : ℂ) * z ∉ L.lattice := by
    intro h
    apply hdn
    have := L.lattice.sub_mem h (hdiff k)
    simpa using this
  rw [← map_nsmul, nsmul_eq_mul, hx _ w881811]
  congr 1
  have hper := L.weierstrassP_add_coe (w734033 L p (k • a)) ⟨_, hdiff k⟩
  simp only at hper
  rw [← hper]
  congr 1
  ring

private lemma w344655 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) :
    w484621 (-a) = w484621 a := by
  unfold w484621
  simp only [Pi.neg_apply, neg_eq_zero, neg_div_neg_eq]

private lemma w237982 (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma w490840 {W : WeierstrassCurve ℂ} {τ μ : ℂ}
    (h : w556194 W.c₄ W.c₆ (UpperHalfPlane.ofComplex τ) μ) : w645424 τ = w420111 W := by
  obtain ⟨hμ, h4, w911673⟩ := h
  have hD := w237982 τ
  have hc := W.c_relation
  rw [h4, w911673] at hc
  have hΔ : W.Δ = μ ^ 12 * (ModularForm.E₄ (UpperHalfPlane.ofComplex τ) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex τ) ^ 2) / 1728 := by
    linear_combination hc / 1728
  unfold w645424 w420111
  rw [hΔ, h4]
  field_simp

private lemma w538753 (p i : ℕ) : w371362 p i * w257589 p i = p := by
  unfold w371362 w257589
  split_ifs <;> ring

private lemma w402751 {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 < w371362 p i ∧ 0 < w257589 p i := by
  have := hp.pos
  unfold w371362 w257589
  split_ifs <;> constructor <;> omega

private lemma w985107 {p : ℕ} (hp : p.Prime) (i : ℕ) {z : ℂ} (hz : 0 < z.im) :
    0 < (w295793 (w371362 p i) (w488632 p i) 0 (w257589 p i) z).im := by
  obtain ⟨hA, hD⟩ := w402751 hp i
  have hA' : (0 : ℝ) < w371362 p i := by exact_mod_cast hA
  have hD' : (0 : ℝ) < w257589 p i := by exact_mod_cast hD
  have e : w295793 (w371362 p i) (w488632 p i) 0 (w257589 p i) z =
      ((w371362 p i : ℝ) / w257589 p i : ℝ) * z +
        ((w488632 p i : ℝ) / w257589 p i : ℝ) := by
    unfold w295793
    push_cast
    field_simp
    ring
  rw [e]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [Complex.im_ofReal_mul]
  positivity

private lemma w645043 {c d : ℤ} (h : c ≠ 0 ∨ d ≠ 0) {w : ℂ} (hw : 0 < w.im) :
    (c : ℂ) * w + d ≠ 0 := by
  intro h0
  have w588651 := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at w588651
  rcases mul_eq_zero.1 w588651 with hc | hw'
  · have hc' : c = 0 := by exact_mod_cast hc
    subst hc'
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
    rcases h with h | h
    · exact h rfl
    · exact h h0
  · linarith

private lemma w884955 (a b c d a' b' d' : ℤ) {z : ℂ} (hd : (d' : ℂ) ≠ 0)
    (hz : (c : ℂ) * ((a' * z + b') / d') + d ≠ 0) :
    w295793 a b c d (w295793 a' b' 0 d' z) =
      w295793 (a * a') (a * b' + b * d') (c * a') (c * b' + d * d') z := by
  have hz' : (c : ℂ) * a' * z + (c * b' + d * d') ≠ 0 := by
    intro h0; apply hz; field_simp; linear_combination h0
  unfold w295793
  push_cast
  simp only [zero_mul, zero_add]
  field_simp
  ring

private lemma w937582 (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    w420111 (w362772 j₀ (0 : ℂ)) = j₀ := by
  rcases hj with rfl | rfl <;>
    simp [w420111, w362772, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> norm_num

private lemma w855151 (j₀ : ℤ) (t : ℂ) : (w362772 j₀ t).b₂ = 0 := by
  unfold w362772; split_ifs <;> simp [WeierstrassCurve.b₂]

private lemma w591855 {p k : ℕ} (w532320 : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ absurd (Nat.le_of_dvd w532320 h) (by omega)

private lemma w505126 {p : ℕ} (hp : p.Prime) {j₀ a b : ℤ} {l : ℕ} {θ : ℂ}
    (hab : w036597 p j₀ a b l θ) : (l : ZMod p) ≠ 0 := by
  intro h
  have w618899 : (p : ℤ) ∣ (l : ℤ) := by exact_mod_cast (ZMod.natCast_eq_zero_iff l p).1 h
  have h1 : (p : ℤ) ∣ 1 := by
    rcases hab.1 with ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩
    · exact (Int.dvd_add_right (dvd_pow w618899 two_ne_zero)).1 h1
    · exact (Int.dvd_add_right (dvd_add (dvd_pow w618899 two_ne_zero) w618899)).1 h1
  exact hp.not_dvd_one (by exact_mod_cast h1)

theorem w626991 : w805265 := by
  intro hA hML w646408 w149565 j₀ p S f a b l θ hj hp h5 hab hf hS w022294
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨τ, μ, w035608, w373281, w551961, w245098⟩ := w598623 j₀ hj
  have w553783 : 0 < (τ 0).im := w245098.self_of_nhds.1
  have hμ0 : μ 0 ≠ 0 := w245098.self_of_nhds.2.1
  have w096587 : ∀ t, ∃ L : PeriodPair, (0 < (τ t).im → μ t ≠ 0 →
      L.ω₁ = 2 * Real.pi / μ t * τ t ∧ L.ω₂ = 2 * Real.pi / μ t) := by
    intro t
    by_cases h : 0 < (τ t).im ∧ μ t ≠ 0
    · obtain ⟨L, h1, h2⟩ := w630846 h.1 h.2
      exact ⟨L, fun _ _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨L, -, -⟩ := w630846 (τ := Complex.I) (μ := 1) (by simp) one_ne_zero
      exact ⟨L, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose w925012 w620509 using w096587
  have hL : ∀ᶠ t in 𝓝 (0 : ℂ), (w925012 t).ω₁ = 2 * Real.pi / μ t * τ t ∧
      (w925012 t).ω₂ = 2 * Real.pi / μ t := by
    filter_upwards [w245098] with t ht using w620509 t ht.1 ht.2.1
  have hPL : ∀ᶠ t in 𝓝 (0 : ℂ), w266749 (w362772 j₀ t) (w925012 t) := by
    filter_upwards [w245098, hL] with t ht hl
    obtain ⟨hμt, h4, w911673⟩ := ht.2
    have w965594 : ((UpperHalfPlane.ofComplex (τ t) : UpperHalfPlane) : ℂ) = τ t := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos ht.1]
    have := hML (UpperHalfPlane.ofComplex (τ t)) (μ t) (w925012 t) hμt (by rw [hl.1, w965594]) hl.2
    exact ⟨by rw [this.1, h4], by rw [this.2, w911673]⟩
  have w157548 : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • S t).xRep 0 = (w925012 t).weierstrassP (w734033 (w925012 t) p (k • a)) := by
    filter_upwards [hPL, hS] with t w618899 hs
    obtain ⟨a, ha, hx⟩ := w388129 hA _ _ w618899 p (S t) hs.1
    exact ⟨a, ha, fun k hk ↦ by rw [hx k hk, w855151]; ring⟩
  obtain ⟨a₀, ha₀, hx₀⟩ := w157548.self_of_nhds
  have w832169 : (1 : ℕ) < p := hp.one_lt
  have hf1 : ContinuousAt (f 1) 0 := (hf 1 one_pos w832169).continuousAt
  have hg0 : f 1 0 = (w925012 0).weierstrassP (w734033 (w925012 0) p a₀) := by
    rw [← (hS.self_of_nhds).2 1 one_pos w832169]
    simpa using hx₀ 1 (by simp)
  have hconst := w622509 w149565 w925012 w035608.continuousAt w373281.continuousAt w553783 hμ0 hL hf1
    ha₀ hg0
  have w159144 : (w925012 0).weierstrassP (w734033 (w925012 0) p (l • a₀)) =
      w551388 j₀ θ ((w925012 0).weierstrassP (w734033 (w925012 0) p a₀)) := by
    have e1 := hx₀ l (w505126 hp hab)
    have e2 := hx₀ 1 (by simp)
    rw [one_smul, one_smul] at e2
    rw [← e1, ← e2, w022294]
  obtain ⟨a', b', c', d', w557112, hfix⟩ := w887942 j₀ hj p a b l θ hab (w925012 0)
    (by rw [hL.self_of_nhds.1, w551961]) hL.self_of_nhds.2 ha₀ w159144
  set i := w484621 a₀ with hi
  set A := w371362 p i
  set B := w488632 p i
  set D := w257589 p i
  have w564942 : ((D : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (w402751 hp i).2.ne'
  have hcd : c' ≠ 0 ∨ d' ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at w557112
    simp at w557112
  have hden : ∀ z : ℂ, 0 < (w295793 A B 0 D z).im →
      (c' : ℂ) * ((A * z + B) / D) + d' ≠ 0 := by
    intro z hz
    have := w645043 hcd hz
    simpa [w295793] using this
  have hAD := w538753 p i
  have w311784 : 0 < (w295793 A B 0 D (τ 0)).im := w985107 hp i w553783
  refine ⟨τ, τ 0, a' * A, a' * B + b' * D, c' * A, c' * B + d' * D, w553783, ?_,
    w035608.continuousAt, rfl, ?_, ?_, ?_, ?_⟩
  · rw [w551961, w358608]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · linear_combination (A * D) * w557112 + hAD
  · rw [w490840 w245098.self_of_nhds.2, w937582 j₀ hj]
  · rw [← w884955 _ _ _ _ _ _ _ w564942 (hden _ w311784), w551961, hfix]
  · filter_upwards [w245098, hL, w157548, hS, hconst] with t hm hl hd hs hc
    obtain ⟨w592850, hat, hxt⟩ := hd
    have hg : f 1 t = (w925012 t).weierstrassP (w734033 (w925012 t) p w592850) := by
      rw [← hs.2 1 one_pos w832169]
      simpa using hxt 1 (by simp)
    have w706694 : w484621 w592850 = i := by
      rcases hc w592850 hat hg with h | h
      · rw [h]
      · rw [h, w344655]
    have hq := w405585 hML w646408 (w362772 j₀ t) p h5 (w855151 j₀ t) hm.1 hm.2
      (w925012 t) hl.1 hl.2 w592850 hat (S t) fun k hk ↦ by
        rw [hxt k (w591855 (by have := (Finset.mem_Ico.1 hk).1; omega)
          (Finset.mem_Ico.1 hk).2), w855151]
        ring
    rw [w706694] at hq
    refine ⟨w490840 hm.2, ?_⟩
    have w962343 := w985107 hp i hm.1
    rw [← w884955 _ _ _ _ _ _ _ w564942 (hden _ w962343), w276555 w557112 w962343,
      hq]

end w387988
