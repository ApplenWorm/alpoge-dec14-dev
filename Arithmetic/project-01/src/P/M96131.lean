import P.M52151
import P.M12365
import P.M83381
import P.M72377

namespace w595962.v274497

open w242173.K w123946 Matrix w807688 NumberField Height Module w544855 v240081 w439130.w611278.v274497
open scoped Polynomial AlgebraicGeometry

namespace w585184

open AlgebraicGeometry CategoryTheory

section
variable [Algebra w340002 ℂ] {K L : w186652}

theorem w308428 (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : w847327 σ L) : σ ∈ w807688.v050344 ((algebraMap w340002 ℂ) '' (K : Set w340002)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact h ⟨x, le hx⟩

theorem v079563 (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : w847327 σ L) : (σ : ℂ →+* ℂ).comp (v929462 K) = v929462 K :=
  RingHom.ext fun x => h ⟨x, le x.2⟩

theorem w609308 {A : w439130.w611278.w864268 K} {σ : ℂ ≃+* ℂ} (hσ : (σ : ℂ →+* ℂ).comp (v929462 K) = v929462 K)
    {P P' : A.v566686 (v929462 K)} : v720516 σ P P' ↔
      (Additive.toMul P').left = Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ (Additive.toMul P).left := by
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro e
    exact ⟨hσ, Over.OverMorphism.ext e.symm⟩

end

theorem w861912 (K L : w870640) [NumberField K] [NumberField L] (D : ℕ) (S : Finset (w793557 K)) (le : K ≤ L)
    (hD : finrank ℚ L ≤ D) (h : ∀ w ∉ S, ¬ w385141 w D.factorial → ∀ g, w827422 w g → ∀ z ∈ L, g.1 z = z) :
    Real.log |(discr L : ℝ)| ≤ D * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
      (D.factorial + w814108.w540565 D : ℕ)) := by
  have r := w814108.w067556 K L D S le hD h
  set Y := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  have Y₀ : 0 ≤ Y := add_nonneg (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _) (by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _)
  have hK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have F₀ : (0 : ℝ) ≤ ((D.factorial + w814108.w540565 D : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hL] at r
  calc _ ≤ (Y / finrank ℚ K + _) * finrank ℚ L := r
    _ ≤ (Y + _) * finrank ℚ L := by gcongr; exact div_le_self Y₀ hK
    _ ≤ (Y + _) * D := by gcongr
    _ = _ := mul_comm _ _

theorem v582706 (G D : ℕ) : Fintype.card (w529675 (Fin G) 4) * w100696 G 4 ≤ w470793 G D := by
  simp only [w470793, w529675, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h₁ : 4 ^ G * 4 ^ G ≤ G + w100696 G 4 + 16 ^ G + D := by
    rw [← mul_pow]
    norm_num
    omega
  have h₂ : w100696 G 4 ≤ G + w100696 G 4 + 16 ^ G + D :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  generalize G + w100696 G 4 + 16 ^ G + D = t at h₁ h₂ ⊢
  calc 4 ^ G * 4 ^ G * w100696 G 4 ≤ t * t := Nat.mul_le_mul h₁ h₂
    _ ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (2 * t + 14) := Nat.pow_le_pow_right (by omega) (by omega)

theorem v258131 (G M d : ℕ) (G₀ : G ≠ 0) (d₀ : d ≠ 0) : 2 * M ^ 4 ≤ d * w933826 G 1 M := by
  unfold w933826
  calc 2 * M ^ 4 = 2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1 := by ring
    _ ≤ (2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1) ^ (2 * G) := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.self_le_factorial _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero d₀)

theorem bound {w187344 C' D F₁ F₂ : ℕ} {s w635076 w444354 hgt ln : ℝ} (w042164 : 1 ≤ w187344) (s₀ : 0 ≤ s) (w089111 : 0 ≤ w635076) (w446350 : 0 ≤ w444354)
    (w718289 : w444354 ≤ D * (s + w635076 + (F₁ + F₂ : ℕ))) (hh : hgt ≤ C' * (1 + w444354)) (hn : ln ≤ w187344 * (1 + hgt)) :
    max ln w444354 ≤ (w187344 * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) : ℕ) * (1 + s + w635076) := by
  push_cast at w718289 ⊢
  have w659642 : (1 : ℝ) ≤ w187344 := Nat.one_le_cast.2 w042164
  have C₀ : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  have D₀ : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have F₀ : (0 : ℝ) ≤ F₁ + F₂ := by positivity
  set R := (1 + (D : ℝ) * (1 + F₁ + F₂)) * (1 + s + w635076)
  have hQ : 1 + w444354 ≤ R := by
    have : (D : ℝ) * (F₁ + F₂) * (s + w635076) ≥ 0 := by positivity
    nlinarith
  have R₁ : 1 ≤ R := le_add_of_nonneg_right w446350 |>.trans hQ
  have e : (w187344 : ℝ) * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) * (1 + s + w635076) = w187344 * (C' + 1) * R := by ring
  rw [e]
  refine max_le ?_ ?_
  · calc ln ≤ w187344 * (1 + hgt) := hn
      _ ≤ w187344 * (1 + C' * (1 + w444354)) := by gcongr
      _ ≤ w187344 * ((C' + 1) * (1 + w444354)) := by gcongr; nlinarith
      _ ≤ w187344 * (C' + 1) * R := by rw [mul_assoc]; gcongr
  · calc w444354 ≤ R := by linarith
      _ = 1 * 1 * R :=      by ring
      _ ≤ w187344 * (C' + 1) * R := by gcongr; linarith

end w585184

open AlgebraicGeometry CategoryTheory w585184 in
theorem w038961 : w556459 → w300461 → w969875 → w956198 → w384642 → w195693 → v269328 →
    w895891 → w727392 := by
  intro principal w460858 w116030 kernel inertia w943044 denom w630204 w158682 M₀ C mono w140021 theta K _ A S good
    w521180
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (w340002 →+* ℂ) := ⟨(IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ).toRingHom⟩
  let _ : Algebra w340002 ℂ := e.toAlgebra
  let B : w589644 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨U, t, u, hu⟩ := w939134 B (e.comp (algebraMap K w340002))
  obtain ⟨m, ⟨w753229⟩⟩ := (w443046.2 K B e).choose_spec 16 (by decide) dvd_rfl
  obtain ⟨k, ⟨Z⟩⟩ := w413444 K B e m w753229.w961102 U t u hu
  obtain ⟨X, hX⟩ := w390378 K B e m w753229.w961102 U t u hu k Z
  have inf := inertia K B e m w753229.w961102 U t u hu k Z X hX
  have w392112 := w086093 w401481
  have sU := w951998 w401481
  have lift := (w486675 w401481 w392112 sU) K B e m w753229.w961102 U t u hu k Z X hX
  set G := 8 * dim B with hG
  set M := w195221 M₀ G with hM
  obtain ⟨W, ψ, χ, i₀, hsum⟩ := principal _ _ _ X
  have sl := w460858 _ _ _ X _ W ψ χ i₀ hsum
  have G₀ : G ≠ 0 := mul_ne_zero (by norm_num) w521180
  have M₀' : M ≠ 0 := mul_ne_zero (w140021 G) (by positivity)
  have w157548 : 4 * (w100696 G 4).factorial ∣ M := dvd_mul_left _ _
  obtain ⟨L, _, z, hKL, w795580, w646642, hzi, w779677⟩ := kernel K e G M W G₀ M₀' (dvd_mul_of_dvd_right (dvd_mul_right 4 _) _)
    (sl.1 e inf.1)
  obtain ⟨⟨f, hf⟩, w578199⟩ := w943044 G M L z hzi M₀' w157548
  set D := finrank ℚ K * w933826 G 1 M with hD
  obtain ⟨n, n₀, hn, w081924, u₀, l, Φ, heq⟩ := denom G M L z hzi M₀' w157548 f D hf w795580
  have hθ := theta G M M₀' (dvd_mul_right _ _) L z
  rw [w646642] at hf w578199 w081924 heq
  have w660186 : ∀ w ∉ S, ¬ w385141 w D.factorial → ∀ g : v419327 K, w827422 w g → ∀ x ∈ L, g.1 x = x := by
    intro w hw w188873 g ⟨E, hE⟩ x hx
    obtain ⟨σ, hσ⟩ := w239205.T.w141057 e g.1
    have w273112 : σ ∈ w807688.v050344 (e '' (K : Set w340002)) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hσ, g.2 y hy]
    have w839613 : w966096 B w := fun g' ⟨E', w745764⟩ j P hj hP => by
      let γ : w340002 ≃ₐ[ℚ] w340002 := AlgEquiv.ofRingEquiv (f := g'.1) fun q => by
        rw [eq_ratCast (algebraMap ℚ w340002), map_ratCast]
      exact good w hw γ (fun y => g'.2 y y.2) ⟨E'.p, E'.prime, E'.e, E'.above, fun y hy => by
        have := w745764 y hy
        rwa [pow_one] at this⟩ j P (by simpa [w385141] using hj) hP
    have w665339 := (sl.2 ⟨σ, w273112⟩).2 E.p E.prime.1 (inf.2 w E g ⟨σ, w273112⟩ w839613 hE hσ)
    have w184345 : D < E.p := by
      by_contra h
      exact w188873 ((w093269 E _).2 (Nat.dvd_factorial E.prime.1.pos (not_lt.1 h)))
    have hp : ¬ E.p ∣ 2 * M ^ 4 := fun h => by
      have := Nat.le_of_dvd (by positivity) h
      have := v258131 G M (finrank ℚ K) G₀ finrank_pos.ne'
      omega
    have mem := (w779677 ⟨σ, w273112⟩).2 fun y hy => w665339 _ y hp hy
    apply e.injective
    rw [← hσ]
    exact mem _ ⟨x, hx, rfl⟩
  have surj : Function.Surjective Z.cover := by
    intro P
    obtain ⟨v, rfl⟩ := hu.surj P
    obtain ⟨R, hR⟩ := Z.w499241.w867373
    refine ⟨R.symm (Z.linear⁻¹ *ᵥ v), ?_⟩
    rw [Z.w673644, ← hR, R.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ Z.det_ne_zero.isUnit, one_mulVec]
  choose x hx using surj
  have w434349 : ∀ a, χ.real ((ψ i₀).real a) = a := by
    obtain ⟨d, d₁, hd⟩ := hsum.scalar
    intro a
    rw [hd, d₁, one_smul]
  have iff : ∀ σ (h : w847327 σ L) b b', W.w581457 ⟨σ, w308428 hKL h⟩ b b' ↔ w581457 (w632358 W.Ω) σ b b' :=
    fun σ h b b' => w116030 G _ W ⟨σ, w308428 hKL h⟩ b b' ((w779677 ⟨σ, w308428 hKL h⟩).1 (w308428 le_rfl h))
  refine ⟨e.toAlgebra, L, ‹_›, V (Fin G), w529675 (Fin G) 4, inferInstance, inferInstance, G, w100696 G 4, n,
    ⟨{ p := w632358 W.Ω
       down := Z.cover.comp χ.real.toAddMonoidHom
       up := fun a => (ψ i₀).real (x a)
       f := f
       le := hKL
       ne := n₀
       w569489 := fun b h => by
         obtain ⟨i, hi⟩ := (w528260 _ _ _ W 4 (by norm_num) ⟨2, rfl⟩).2.1 b
         exact hi (congrFun h i)
       down_up := fun a => by
         change Z.cover (χ.real ((ψ i₀).real (x a))) = a
         rw [w434349]
         exact hx a
       w898501 := fun σ h b => (w392112 _ _ _ W ⟨σ, w308428 hKL h⟩ b).imp fun b' hb => (iff σ h b b').1 hb
       w736079 := fun σ h b b' c c' hb hc => (iff σ h _ _).1 (w740172 w401481 w392112 sU _ _ _ W _ _ _ _ _
         ((iff σ h _ _).2 hb) ((iff σ h _ _).2 hc))
       w039551 := fun σ h b b' hb => (w609308 (v079563 hKL h)).2
         ((lift.2.2 ⟨σ, w308428 hKL h⟩ _ _).1 ((sl.2 ⟨σ, w308428 hKL h⟩).1 b b' ((iff σ h b b').2 hb)))
       w787028 := fun σ h a a' ha => (iff σ h _ _).1 (w656138.w913894 (hsum.embedding i₀)
         ((lift.2.2 ⟨σ, w308428 hKL h⟩ _ _).2 (by
           have h₁ := congrArg w300491.v207258 (hx a)
           have h₂ := congrArg w300491.v207258 (hx a')
           exact h₂.trans (((w609308 (v079563 hKL h)).1 ha).trans (congrArg (_ ≫ ·) h₁.symm)))))
       w881236 := w081924
       dependent := w578199
       equations := ⟨u₀, l, Φ, heq⟩
       w630204 := by
         obtain ⟨b, hb₁, hb₂, w877967⟩ := w630204 K B e m w753229.w961102 U t u hu k Z X G W χ f hX
           (fun a => ⟨_, w434349 a⟩) hf
         obtain ⟨χ', hχ'⟩ := (w158682 K ℂ A (v929462 K)).2.2.1 (Z.cover (χ.real b)) w877967
         exact ⟨b, χ', hb₁, hb₂, hχ'⟩ }⟩, ?_, ?_⟩
  · exact (v582706 G D).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · have w446350 : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _
    have hh : logHeight z.y ≤ C (G + M + D) * (1 + Real.log |(discr L : ℝ)|) :=
      hθ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (by omega))) (by linarith))
    exact bound (Nat.one_le_pow _ _ (by positivity)) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
      (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) w446350 (w861912 K L D S hKL w795580 w660186) hh hn

end w595962.v274497
