import P.M45589
import P.M94213
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w713244 w230034 w593714 w249103 w922871 w960584 w396367 v385319 pp w642604)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {m n p : Type}
theorem w962158.mul [Fintype n] {D D' : ℕ} {α : Matrix m n ℚ} {β : Matrix n p ℚ} (h : w962158 D α) (h' : w962158 D' β) :
    w962158 (D * D') (α * β) := by
  obtain ⟨a, A, e⟩ := h
  obtain ⟨b, B, e'⟩ := h'
  refine ⟨Nat.mul_pos a b, A * B, (Matrix.map_mul (f := Int.castRingHom ℚ)).trans ?_⟩
  erw [e, e']
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul]
theorem w962158.int (A : Matrix m n ℤ) : w962158 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨one_pos, A, by simp⟩
theorem w962158.up {D D' : ℕ} {α : Matrix m n ℚ} (h : w962158 D α) (h' : 0 < D') : w962158 (D * D') α := by
  obtain ⟨a, A, e⟩ := h
  refine ⟨Nat.mul_pos a h', (D' : ℤ) • A, ?_⟩
  rw [mul_comm, Nat.cast_mul, ← smul_smul, ← e]
  ext; simp
end
theorem w962158.v308409 {D : ℕ} {α : v460876 g ℚ} (s : α ∈ symplecticGroup (Fin g) ℚ) (h : w962158 D α) : w962158 D α⁻¹ := by
  obtain ⟨a, A, e⟩ := h
  have j : v886128 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [v886128, J, one_apply]
  refine ⟨a, -J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ, ?_⟩
  change v886128 _ = _
  rw [w047994.w231131, w047994.w231131, w047994.w347149, j, SymplecticGroup.inv_eq_symplectic_inv _ s, v886128, transpose_map, e]
  simp
theorem w962158.v796793 {D : ℕ} {α β : v460876 g ℚ} {u u' u'' : ℕ → v460876 g ℤ} (h : w962158 D α) (l : w502244 u u'' α β)
    (i : ∀ N, 0 < N → w217070 N (u' N * u N) 1) : w962158 D β := by
  obtain ⟨a, A₁, e⟩ := h
  obtain ⟨D₀, A, B, d, eA, eB, c⟩ := l
  have d' : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.ne'
  have x : D • A = D₀ • A₁ := Matrix.ext fun i j => Int.cast_injective (α := ℚ) (by
    have p := congrFun (congrFun e i) j
    have q := congrFun (congrFun eA i) j
    simp only [v886128, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul] at p q ⊢
    push_cast
    rw [p, q]; ring)
  have y : w217070 D₀ (D • B) 0 := by
    have c1 := w047994.w343131.1 (c D₀ d)
    have w674330 := w047994.w343131.1 (i D₀ d)
    have z : w217070 D₀ (D₀ • A₁) 0 := fun i j => ⟨A₁ i j, by rw [sub_zero, Matrix.smul_apply, nsmul_eq_mul]⟩
    rw [← x, w047994.w343131] at z
    rw [map_mul, map_one, mul_eq_one_comm] at w674330
    simp only [map_mul, map_nsmul, map_zero, w047994.w343131] at c1 z ⊢
    rw [← mul_one (D • _), ← w674330, ← mul_assoc, smul_mul_assoc, ← c1, ← mul_smul_comm, z, mul_zero, zero_mul]
  choose C hC using y
  refine ⟨a, of C, Matrix.ext fun i j => mul_left_cancel₀ d' ?_⟩
  have p := congrArg (Int.cast : ℤ → ℚ) (hC i j)
  have q := congrFun (congrFun eB i) j
  rw [sub_zero, Matrix.smul_apply] at p
  simp only [v886128, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, of_apply] at p q ⊢
  push_cast at p
  rw [← p, q]; ring
theorem w504112 {α β : v460876 (g + r) ℚ} (h : v879467 α) (h' : v879467 β) : v879467 (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩
theorem w236078 : v879467 (1 : v460876 (g + r) ℚ) := ⟨one_mem _, fun _ => one_mulVec _⟩
theorem w303234 (E : Ext) {α : v460876 (g + r) ℚ} (h : v879467 α) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) : w913766 α⁻¹ (w913766 α T) = T := by
  rw [← ((E.w222759.2.2.2.1 g r T hT).2.2.2 α h).2.2 _ (E.w222759.2.2.2.2.2.1 g r α h).1,
    nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), ((E.fr.hL2 _).2.2.1 T).1]
theorem w064372 {Y Y' : ℕ} {𝔨 : Lie g} {B : Submodule ℚ (w228282.w772616 g r ℚ)} {L : Sub r} (t : w632594 Y 𝔨 B L) (h : Y ≤ Y') :
    w632594 Y' 𝔨 B L := ⟨t.1, w799569 t.2.1 h, w799569 t.2.2.1 h, w799569 t.2.2.2 h⟩
theorem w875545 {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (w841755 : w521616 g r M 𝒯) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    co M T ≠ 0 := fun e => ((w841755.off T hT).2 none).elim fun c h => h (congrFun e _)
theorem w755406 (E : Ext) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (w841755 : w521616 g r M 𝒯) {σ : ℂ ≃+* ℂ} {T U V : w300491 (g + r)}
    (a : F.v089376 (w982834 g r) (co M) σ T U) (b : F.v089376 (w982834 g r) (co M) σ T V) :
    ∃ γ, v879467 γ ∧ w962158 1 γ ∧ V = w913766 γ U := by
  obtain ⟨γ, h, e⟩ := w841755.sep U a.2.1 V b.2.1 (w958780 ((w175206 b.2.2).trans (w175206 a.2.2).symm))
  exact ⟨v886128 γ.1, ((E.w222759.2.1 g r).2.2.1 γ ((w841755.mem γ).1 h).1).1, w962158.int _, e.trans ((E.fr.hL2 _).1 _ _)⟩

theorem w714572 : w611387 := by
  intro E g2 h0 hQ hL hD hN hH hP hB g
  obtain ⟨-, -, -, good, w841755, gc⟩ := E.b
  refine w583910 (w258983 (hH g) (w166279 _ (g + 1) fun a _ => w258983 (hP a) (good a))) fun M M0 ⟨hH, lv⟩ r => ?_
  obtain ⟨cN, hN⟩ := hN g r
  obtain ⟨cH, hH⟩ := hH r
  choose! w593578 hP using fun a ha => (lv a ha).1 (g - a) r
  choose w809109 hL using fun a => hL a r
  choose w430135 hQ using fun a => hQ a r
  obtain ⟨c1, h1⟩ := w419407 (fun a => w593578 a + w809109 a + w430135 a + cH + Fintype.card (w247873 a r M) ^ 2) g
  have w864074 := (w682678.v011996.add w682678.v224196).pow cN
  have w119351 := (w864074.add w682678.v224196).pow c1
  obtain ⟨c, hc⟩ := (((w682678.const c1).mul (w119351.mul (w119351.add w682678.v122109))).add (w119351.mul w119351)).add
    ((((w864074.mul w119351).add ((w119351.add w864074).add (((w682678.v122109.add w682678.v011996).add w682678.v224196).pow c1))).add w682678.v224196).pow c1)
  refine ⟨c, fun X T k _ y w468464 hT w726233 => ?_⟩
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, w957154, eα, t, ad, w573381, ins⟩ := hN X T hT.1 w726233
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, w113447⟩ := (lv (g₀ + g₁) (by omega)).2
  obtain ⟨_, _, w263607⟩ := (lv g₀ (by omega)).2
  obtain ⟨_, _, w878306⟩ := (lv g₁ (by omega)).2
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change w913766 α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, w763186, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad w573381
  have := p₂.2.1
  have := w086941 k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl w957154 (by omega)
  have w780697 := up X Y (w593578 g₁) le_rfl le_rfl (by omega)
  have hX := (hc X w468464).2
  beta_reduce at hX
  have w105420 : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 w780697 w105420 hX1
  refine ⟨g₀, by omega, T₀ + v394629 g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' w284486 𝔲 Z hu z w391106 w718523 nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ w593578 g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have w253539 := w552000 y
    have a := ((h0.1 _ _).2.2.2 k y (w875545 (w841755 _ r M _ _ w113447) hT.1) hT.2.2).1
    have a₁ : w958879 (co M (w398810 T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : w958879 (co M (T₀ + v394629 g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (w247873 g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (w875545 (w841755 _ r M _ _ w263607) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (w247873 g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have w752523 := w966549 nb
  obtain ⟨n₁, s1, s2, w624511, -⟩ := shift E m₁ w763186.neg
  have w365774 := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S w763186
  have w899181 : w228282.w668408 (mk true 𝔨 B L) (T₁ + v394629 g₁ (-S)) := ((E.w222759.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ w573381, by rwa [w624511, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, w441057⟩ := gc _ r M M0 w113447.w670872 σ (w292822 M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, w503865⟩ := gc _ r M M0 w263607.w670872 σ (w292822 M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 w878306.w670872 σ (w292822 M0 z) _ n₁
  obtain ⟨γ, w096850, w812428, rfl⟩ := w755406 E (w841755 _ r M _ _ w113447) w441057 w391106
  obtain ⟨γ₀, w300266, w307537, e₀⟩ := w755406 E (w841755 _ r M _ _ w263607) w718523 w503865
  have w314755 := hQ g₀ γ₀ 1 1 _ Z _ _ w300266 w236078 w307537 (w047994.w545080 ▸ w962158.int 1) (w463892 hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at w314755
  obtain ⟨w188269, mk₂, -⟩ := ((E.w670872.2.1 _ _).1 σ _ _ _ (((E.w670872.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (v201174 r)
  change w219914 σ (w398810 _ _) (w398810 _ _) _ at mk₂
  rw [w365774, ← eα] at mk₂
  obtain ⟨β, pβ, w265582, eβ⟩ := g2 _ r σ T U _ u w188269 α pα mk mk₂
  obtain ⟨u', -, w542239⟩ := ((E.w670872.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, w395336, B', w191536, w460098, w828879, t', w653472⟩ := hL g₁ σ _ _ _ Y 𝔨 B L mk₁ t w899181
  obtain ⟨β₂, w855865, w596518, w596989⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ w191536 w460098
  have w941444 := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ w809109 g₁ + Y) _ 𝔨 B w395336 B' L 𝔲 (w064372 t (Nat.le_add_left _ _))
    (w064372 t' (Nat.le_add_right _ _)) w899181 w653472 hu (w365774.symm ▸ ins) w314755
  rw [w365774, ← eα, ← w596989, eβ, ← ((E.w222759.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ w855865] at w941444
  have w016052 := w504112 w855865 pβ
  have w512468 := (E.w222759.2.2.2.2.2.1 _ r _ w016052).1
  have w178199 := hQ _ (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (w504112 w096850 w512468) (E.w222759.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using w812428.mul ((w596518.mul (dα.v796793 w265582 w542239)).v308409 w016052.1)) ((dα.v308409 pα.1).up w460098.1) hu w941444
  rw [w303234 E pα hT.1, ((E.w222759.2.2.2.1 _ r _ ((E.w222759.2.2.2.1 _ r U mk.tgt).2.2.2 _ w016052).1).2.2.2 _ w512468).2.2 _ w096850,
    w303234 E w016052 mk.tgt] at w178199
  refine w623061 w178199 (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (w809109 g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 w957154).trans v2
    have w490815 : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast w828879) v1
    have w269817 : (1 + Z + 2) ^ w430135 g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end w228282.w580425
