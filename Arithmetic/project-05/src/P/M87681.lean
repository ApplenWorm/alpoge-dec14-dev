module
public import P.M85497
public import P.M49596
public import P.M38485
public import P.M77053

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w630223 (e H : ℕ) : ℕ :=
  e * w558655 e (e * H) + e * w558655 e H +
    (e + 1) * H * ((e + 1) * H + 1) ^ e + 1

theorem w738155 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    w630223 e H ≤ w630223 e' H' := by
  unfold w630223
  gcongr
  all_goals first
    | exact w555853 he (Nat.mul_le_mul he hH)
    | exact w555853 he hH
    | omega

theorem w257736 : Primrec₂ w630223 := by
  have w462571 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun q : ℕ × ℕ => q.1 := Primrec.fst
  have hR' : Primrec fun q : ℕ × ℕ => w558655 q.1 (q.1 * q.2) :=
    w718374.comp hE (Primrec.nat_mul.comp hE Primrec.snd)
  have hR : Primrec fun q : ℕ × ℕ => w558655 q.1 q.2 :=
    w718374.comp hE Primrec.snd
  have hA : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp hE (Primrec.const 1)) Primrec.snd
  have hM : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 * ((q.1 + 1) * q.2 + 1) ^ q.1 :=
    Primrec.nat_mul.comp hA (w462571.comp (Primrec.nat_add.comp hA (Primrec.const 1)) hE)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hE hR') (Primrec.nat_mul.comp hE hR)) hM) (Primrec.const 1)

private lemma w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w337037 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ w372658 f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma w592312 {p g G Q : ℚ[X]} {N n : ℕ} (hn : n ≠ 0)
    (hQ : G ^ N = g.comp p * Q)
    (hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1)
    (w293824 : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1)
    {F : Type} [Field F] [NumberField F] (x : F) (hG : aeval x G ≠ 0) :
    w372658 g (aeval x p) ≤ w372658 G x + log n := by
  have hQf : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1}.Finite :=
    ((w843610 x).union (w949976 hG)).subset fun _ w573381 => w573381
  have key := w981489
    (P := fun v => 1 < v.valuation F (aeval x p) ∨ v.valuation F (aeval (aeval x p) g) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1)
    (R := fun v => (n : 𝓞 F) ∈ v.asIdeal) hQf (w584144 hn) (by
      intro v w573381
      refine (em ((n : 𝓞 F) ∈ v.asIdeal)).elim Or.inr fun hR => Or.inl ?_
      refine (em (1 < v.valuation F x)).elim Or.inl fun hx => Or.inr ?_
      have hx' : v.valuation F x ≤ 1 := not_lt.mp hx
      rcases w573381 with w573381 | w573381
      · exact absurd (hnp F x v hR hx') (not_le.mpr w573381)
      · have h1 : v.valuation F (aeval x (G ^ N)) < 1 := by
          rw [hQ, map_mul, aeval_comp, map_mul]
          exact mul_lt_one_of_lt_of_le w573381 (w293824 F x v hR hx')
        rw [map_pow, map_pow] at h1
        by_contra h
        exact absurd h1 (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp h) N)))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hc := w442970 F n hn
  unfold w372658
  refine (div_le_div_of_nonneg_right key hd).trans ?_
  rw [add_div]
  linarith

private lemma w595697 {P : ℚ[X]} {e H : ℕ} (h : w196375 P e H) :
    ∃ P' : ℤ[X], P'.map (Int.castRingHom ℚ) = P ∧ ∀ i, |P'.coeff i| ≤ (H : ℤ) := by
  obtain ⟨P', hP'⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨P', hP', fun i => ?_⟩
  obtain ⟨z, w787437, hz⟩ := h.2 i
  have h1 := congrArg (fun Q => Q.coeff i) hP'
  simp only [coeff_map, eq_intCast] at h1
  rwa [show P'.coeff i = z by exact_mod_cast h1.trans hz.symm]

private lemma w735471 {F : Type} [Field F] [NumberField F] (P : ℤ[X]) {x : F}
    (v : HeightOneSpectrum (𝓞 F)) (hx : v.valuation F x ≤ 1) :
    v.valuation F (aeval x (P.map (Int.castRingHom ℚ))) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, coeff_map]
  refine mul_le_one' ?_ (pow_le_one' hx i)
  have h : algebraMap ℚ F (Int.castRingHom ℚ (P.coeff i)) = algebraMap (𝓞 F) F (P.coeff i : 𝓞 F) := by
    simp
  rw [h]
  exact v.valuation_le_one _

private lemma w542680 {P G : ℚ[X]} {e M e' H' N : ℕ} (hP0 : P ≠ 0) (hP : w196375 P e M)
    (hG : w196375 G e' H') (hPG : P ∣ G ^ N) :
    ∃ (n : ℕ) (Q : ℚ[X]), 0 < n ∧ n ≤ M ∧ G ^ N = P * Q ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
        (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1 := by
  obtain ⟨f, hf, hfM⟩ := w595697 hP
  obtain ⟨g, hg, -⟩ := w595697 (hG.pow N)
  have w029106 : f ≠ 0 := by rintro rfl; exact hP0 (by rw [← hf, Polynomial.map_zero])
  have w621878 : ((f.content.natAbs : ℕ) : ℤ) = f.content :=
    Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have w143865 : 0 < f.content.natAbs := Int.natAbs_pos.2 (mt content_eq_zero_iff.1 w029106)
  have w044520 : P = C ((f.content.natAbs : ℕ) : ℚ) * f.primPart.map (Int.castRingHom ℚ) := by
    rw [← hf]
    conv_lhs => rw [eq_C_content_mul_primPart f]
    rw [Polynomial.map_mul, map_C, ← w621878]
    simp
  have hdvd : f.primPart.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
    rw [hg]
    exact (Dvd.intro_left _ w044520.symm).trans hPG
  obtain ⟨Q₁, hQ₁⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ f.isPrimitive_primPart).2 hdvd
  refine ⟨f.content.natAbs, C ((f.content.natAbs : ℚ)⁻¹) * Q₁.map (Int.castRingHom ℚ), w143865, ?_, ?_, ?_⟩
  · have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 w029106
    have h1 : f.content.natAbs ∣ f.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hlc) h1
    have h3 : (f.leadingCoeff.natAbs : ℤ) ≤ M := by
      rw [Int.natCast_natAbs]
      exact hfM f.natDegree
    omega
  · have hc : C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (by exact_mod_cast w143865.ne'), C_1]
    rw [← hg, hQ₁, Polynomial.map_mul, w044520]
    calc _ = C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) *
          (f.primPart.map (Int.castRingHom ℚ) * Q₁.map (Int.castRingHom ℚ)) := by rw [hc, one_mul]
      _ = _ := by ring
  · intro F _ _ x v hn hx
    rw [map_mul, aeval_C, map_mul]
    refine mul_le_one' (le_of_eq ?_) (w735471 Q₁ v hx)
    have h1 : v.valuation F (algebraMap (𝓞 F) F (f.content.natAbs : 𝓞 F)) = 1 :=
      v.valuation_eq_one_iff_notMem.2 hn
    simp only [map_natCast] at h1
    simp only [map_inv₀, map_natCast, h1, inv_one]

theorem w047427 {p g G : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree)
    (w839725 : g.comp p = derivative p * G) (w736210 : G ≠ 0) (hN : ∃ N : ℕ, g.comp p ∣ G ^ N) (hp : w196375 p e H)
    (hg : w196375 g e H) (w391614 : w196375 G e H) {ε w217210 : ℝ} (hε0 : 0 < ε) (w376090 : 0 ≤ w217210)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : -log 2 ≤ B)
    (w706694 : w958199 F g (ε / p.natDegree) (B + w217210)) : w958199 F G ε (B + (w217210 + w630223 e H)) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp1
  have hp' : derivative p ≠ 0 := fun h => by have := derivative_eq_zero.mp h; omega
  have w119855 : 1 ≤ H := by
    obtain ⟨z, hz, w042980⟩ := hp.2 p.natDegree
    have w333658 : z ≠ 0 := by
      rintro rfl
      exact hp0 (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, ← w042980]; simp))
    exact_mod_cast (Int.one_le_abs w333658).trans hz
  have w337891 : g.comp p ≠ 0 := by rw [w839725]; exact mul_ne_zero hp' w736210
  obtain ⟨N, hN⟩ := hN
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (e + 1) * H * ((e + 1) * H + 1) ^ e := ⟨_, rfl⟩
  obtain ⟨n, Q, w143865, w715728, hQ, w293824⟩ := w542680 w337891 (hg.comp hp) w391614 hN
  rw [← hM] at w715728
  have w828262 : w367886 (1 : ℚ[X]) e H := w196375.w671067 ⟨by simp, fun i => ⟨if i = 0 then 1 else 0,
    by split_ifs <;> simp; omega, by simp only [coeff_one]; split_ifs <;> simp_all⟩⟩ w119855
  have hc := fun x : F => w451622 isCoprime_one_right (hp.w671067 w119855) w828262 F x
  have w954584 := w267874 hp'
    (hp.v367928.w671067 (by simpa using Nat.mul_le_mul (hp1.trans hp.1) w119855)) F
  have hK : ((w630223 e H : ℕ) : ℝ) =
      e * (w558655 e (e * H) : ℝ) + e * (w558655 e H : ℝ) + M + 1 := by
    rw [hM]; unfold w630223; push_cast; ring
  have w640334 : (0 : ℝ) ≤ w558655 e H := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have w221876 : 0 ≤ e * (w558655 e H : ℝ) ∧ 0 ≤ e * (w558655 e (e * H) : ℝ) :=
    ⟨mul_nonneg he0 w640334, mul_nonneg he0 (Nat.cast_nonneg _)⟩
  have w463900 : log 2 < 1 ∧ log (n : ℝ) ≤ M := ⟨by linarith [Real.log_two_lt_d9], by
    linarith [Real.log_le_sub_one_of_pos (x := (n : ℝ)) (by exact_mod_cast w143865),
      (by exact_mod_cast w715728 : (n : ℝ) ≤ M)]⟩
  have hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1 := by
    intro F _ _ x v _ hx
    obtain ⟨P, hP, -⟩ := w595697 hp
    exact hP ▸ w735471 P v hx
  have w096494 : (G.natDegree : ℝ) ≤ e := by exact_mod_cast w391614.1
  have w876653 : (g.natDegree : ℝ) ≤ e := by exact_mod_cast hg.1
  have hm0 : (0 : ℝ) < p.natDegree := by exact_mod_cast hp1
  have w083233 : g.natDegree * p.natDegree + 1 = p.natDegree + G.natDegree := by
    have h := congrArg natDegree w839725
    rw [natDegree_comp, natDegree_mul hp' w736210, natDegree_derivative] at h
    omega
  set a : ℝ := (g.natDegree : ℝ) - 1 - ε / p.natDegree with w112074
  have w795580 : (G.natDegree : ℝ) - 1 - ε = p.natDegree * a := by
    have h := congrArg (Nat.cast (R := ℝ)) w083233
    push_cast at h
    rw [w112074]; field_simp; linarith
  have w626808 : a ≤ e := by linarith [div_pos hε0 hm0]
  intro x w860779
  have htx := w552000 x
  have htc := w337037 G x
  rw [hK]
  by_cases hx : aeval x (derivative p) = 0
  · have h2 : ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ e * (w558655 e (e * H) : ℝ) :=
      calc ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ G.natDegree * ht x := by nlinarith
        _ ≤ e * (w558655 e (e * H) : ℝ) := mul_le_mul w096494 (w954584    x hx) htx he0
    linarith
  rw [w795580]
  by_cases ha : 0 ≤ a
  · have hgx : aeval (aeval x p) g ≠ 0 := by rw [← aeval_comp, w839725, map_mul]; exact mul_ne_zero hx w860779
    have h1 : a * ht (aeval x p) ≤ w372658    g (aeval x p) + (B + w217210) := w706694 (aeval x p) hgx
    have h2 := hc x
    simp only [map_one, div_one, natDegree_one, Nat.max_zero] at h2
    have h3 : (p.natDegree : ℝ) * ht x - w558655 e H ≤ ht (aeval x p) := by
      linarith [(abs_le.mp h2).1]
    have h4 := w592312 w143865.ne' hQ hnp     w293824 x w860779
    have h5 : a * (p.natDegree * ht x - w558655 e H) ≤ a * ht (aeval x p) :=
      mul_le_mul_of_nonneg_left h3 ha
    have w911673 : a * (w558655 e H : ℝ)      ≤ e * w558655 e H :=
      mul_le_mul_of_nonneg_right w626808 w640334
    nlinarith
  · have h1 : (p.natDegree : ℝ) * a * ht x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm0.le (not_le.mp ha).le) htx
    linarith

end w387988
