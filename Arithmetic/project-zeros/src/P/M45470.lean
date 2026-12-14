module
public import P.M91504
public import P.M01237
public import P.M69489
public import P.M85948
public import P.M58901
public import P.M54941
public import P.M38294
public import P.M79580
public import P.M93060

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w692382
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w342624 {R : Type*} [MetricSpace R] [w903466 R] [v767560 R] (x y : R) :
    w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h := w933315 x y (0 : R) 0
  have h0 : (0 : R) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem v113546 {R : Type*} [MetricSpace R] [w903466 R] [v767560 R] (A A'' U B B' w092232 : R) (δ N : ℝ)
    (hU : dist U B ≤ δ) (hA : dist A A'' ≤ δ) (hK : w530770 A'' B ≤ w530770 A'' B' + δ) (hB' : dist w092232 B' ≤ δ)
    (n746359 : w225675 A ≤ N) (w523663 : w225675 B ≤ N) (w386597 : w225675 B' ≤ N) :
    w530770 A U ≤ w530770 A w092232 + δ * (1 + 4 * N) := by
  have f1 := (abs_le.1 (w903466.w366186 A U B)).2
  have f2 := (abs_le.1 (w903466.w366186 B A A'')).2
  have w207706 := (abs_le.1 (w903466.w366186 B' A'' A)).2
  have w816711 := (abs_le.1 (w903466.w366186 A B' w092232)).2
  rw [w903466.w044525 B A, w903466.w044525 B A''] at f2
  rw [w903466.w044525 B' A'', w903466.w044525 B' A] at w207706
  have g1 : w225675 A * dist U B ≤ N * δ := mul_le_mul n746359 hU dist_nonneg ((w903466.w603083 A).trans n746359)
  have g2 : w225675 B * dist A A'' ≤ N * δ := mul_le_mul w523663 hA dist_nonneg ((w903466.w603083 B).trans w523663)
  have w731638 : w225675 B' * dist A'' A ≤ N * δ :=
    mul_le_mul w386597 (by rw [dist_comm]; exact hA) dist_nonneg ((w903466.w603083 B').trans w386597)
  have w969539 : w225675 A * dist B' w092232 ≤ N * δ :=
    mul_le_mul n746359 (by rw [dist_comm]; exact hB') dist_nonneg ((w903466.w603083 A).trans n746359)
  linarith

theorem w595755 {Z : ℝ} (w512847 : 100 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 3))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1))) ≤ (Z ^ k)⁻¹ := by
  have w019127 : 0 < Z := by linarith
  have h1 : Z ≤ Z ^ (κ + 1) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (κ + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : 1 ≤ Z ^ (κ + 1) := le_trans (by linarith) h1
  have hZ2 : (13 : ℝ) ≤ Z ^ 2 := by nlinarith
  have h3 : Z ^ (κ + 1) * 13 ≤ Z ^ (κ + 1) * Z ^ 2 := mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have hW : 1 + 4 * (2 * Z + Z ^ (κ + 1)) ≤ Z ^ (κ + 1) * Z ^ 2 := by linarith
  have w462571 : Z ^ (k + κ + 3) = Z ^ k * (Z ^ (κ + 1) * Z ^ 2) := by ring
  rw [w462571]
  have hpos : 0 < Z ^ (κ + 1) * Z ^ 2 := by positivity
  have hk : 0 < Z ^ k := by positivity
  have w842435 := hpos.ne'
  have hk' := hk.ne'
  calc (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1)))
      ≤ (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (Z ^ (κ + 1) * Z ^ 2) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (Z ^ k)⁻¹ := by field_simp

theorem v537254 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : w354910 L) (a b : ν → w354910 L)
      (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
      (T : ν → w131897 → w778835 E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.w323743 m a₁ (E.P ^ e * E.Υ ^ 2) → E.w323743 m a₀ (E.P ^ e) → E.w323743 m a₀ (E.P ^ e * E.Υ ^ 4) →
      E.w323743 m s₀ (E.P ^ e) → E.w323743 m s₀ (E.P ^ e * E.Υ ^ 2) → E.w323743 m s₁ (E.P ^ e) →
      E.w323743 m s₁ (E.P ^ e * E.Υ ^ 2) → E.w323743 m s₁ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.w323743 m (a z) (E.P ^ e)) → (∀ z, E.w323743 m (b z) (E.P ^ e)) →
      E.w328791 m r (E.Z ^ k')⁻¹ a₁ → E.w328791 m r (E.Z ^ k')⁻¹ a₀ → E.w328791 m r (E.Z ^ k')⁻¹ s₀ →
      E.w328791 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.w328791 m r (E.Z ^ k')⁻¹ (a z)) →
      (∀ z, E.w328791 m r (E.Z ^ k')⁻¹ (b z)) →
      E.v886155 m r (E.P ^ e) → E.v886155 m r (E.P ^ e * E.Υ ^ 2) → E.v886155 m r (E.P ^ e * E.Υ ^ 4) →
      w369767 (fun ω => (X ω, Y ω, fun z => T z ω)) →
      w530770 (E.S.v040221 (E.ℛ.w293067 a₁ _ X ⊞₂ E.ℛ.w293067 a₀ _ Y ⊞₂ E.w158919 a (fun _ => E.P ^ e) T))
               (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 X Y) ⊞₂ E.ℛ.w293067 s₀ _ Y ⊞₂ E.w158919 b (fun _ => E.P ^ e) T)) ≤
        w530770 (E.S.v040221 (E.ℛ.w293067 a₁ _ X ⊞₂ E.ℛ.w293067 a₀ _ Y ⊞₂ E.w158919 a (fun _ => E.P ^ e) T))
          (E.S.v040221 (E.ℛ.w293067 s₀ _ X ⊞₂ E.ℛ.w293067 s₁ _ Y ⊞₂ E.w158919 b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, hSt⟩ := star (L := L) κ (k + κ + 3)
  obtain ⟨k₂, c₂, hR⟩ := w939637.w367672 (L := L) κ (k + κ + 3)
  obtain ⟨c₃, hK⟩ := w766123.v959090 (L := L) κ (k + κ + 3)
  obtain ⟨c₄, hN1⟩ := w776504 (L := L)
  obtain ⟨w319233, w679712⟩ := w696611 (L := L) κ
  refine ⟨max k₁ k₂, c₁ + c₂ + c₃ + c₄ + w319233, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X Y T hν hr w795422 hs w659669 w545235 w399320 w052412 w081842 fs₁ w793368 w315196 fa fb
    w120427 w801655 rs₀ rs₁ w425014 w744003 w867829 w210527 w797707 hU
  have w371426 : E.v364617 c₁ := hE.mono (by omega)
  have w463963 : E.v364617 c₂ := hE.mono (by omega)
  have w530396 : E.v364617 c₃ := hE.mono (by omega)
  have w486294 : E.v364617 c₄ := hE.mono (by omega)
  have w700099 : E.v364617 w319233 := hE.mono (by omega)
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) ≤ E.Z := by linarith
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have hl₁ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ w081952 (le_max_left _ _))
  have hl₂ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₂)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ w081952 (le_max_right _ _))
  have m₁ : ∀ s, E.w328791 m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.w328791 m r (E.Z ^ k₁)⁻¹ s :=
    fun s h => w328791.mono le_rfl le_rfl hl₁ h
  have m₂ : ∀ s, E.w328791 m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.w328791 m r (E.Z ^ k₂)⁻¹ s :=
    fun s h => w328791.mono le_rfl le_rfl hl₂ h
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := w200861.w009327 (Θ := w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have w531711 := w362694.w981116 hH
  have w286148 := w643995.w712482 E r e X Y H T w795422 w531711
  have hUV : w369767 (fun ω => (X ω, E.w302592 r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) := by
    have h1 := w063112.w523873 w286148
      ({ toFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         invFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         left_inv := fun p => by simp
         right_inv := fun p => by simp } :
        w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → w778835 E.w.D (E.P ^ e)) ≃
          w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → w778835 E.w.D (E.P ^ e)))
    convert h1 using 1
    funext ω
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    show _ = E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X ω j - (((X ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    simp [w541013.w947723]
  have w275999 : w369767 X := w063112.w812984 (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have w492727 := w063112.w949131 (E := X) (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have w292639 : w369767 Y := w063112.w812984 (E' := fun ω (z : ν) => T z ω) w492727
  have w173687 : ∀ z, w369767 (T z) := (w834876.1 (w063112.w949131 (E := Y) (E' := fun ω (z : ν) => T z ω) w492727)).1
  have w371077 : w369767 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) :=
    w063112.w812984 (E' := fun ω (z : ν) => T z ω)
      (w063112.w949131 (E := X) (E' := fun ω => (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) hUV)
  have w259060 : w369767 (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) :=
    w063112.w812984 (E' := fun ω (z : ν) => T z ω) (w063112.w949131 (E := X) w286148)
  have n1 : ∀ (q : ℕ) [NeZero q] (s : w354910 L) (W : w131897 → w778835 E.w.D q), E.w323743 m s q → w369767 W →
      w225675 (E.ℛ.w293067 s q W) ≤ E.Z := by
    intro q _ s W hf hw
    exact (pow_le_pow_iff_left₀ (w903466.w603083 _) w019127 two_ne_zero).1 (hN1 E w486294 m q s W hf hw)
  have w074350 : ∀ x₁ x₂ x₃ : E.w.W.M.F, w225675 x₁ ≤ E.Z → w225675 x₂ ≤ E.Z → w225675 x₃ ≤ E.Z ^ (κ + 1) →
      w225675 (E.S.v040221 (x₁ ⊞₂ x₂ ⊞₂ x₃)) ≤ 2 * E.Z + E.Z ^ (κ + 1) := by
    intro x₁ x₂ x₃ h₁ h₂ h₃
    have hn : w225675 (E.S.v040221 (x₁ ⊞₂ x₂ ⊞₂ x₃)) = w225675 (x₁ ⊞₂ x₂ ⊞₂ x₃) := (E.S.res.w194888 _).2
    rw [hn]
    have := w342624 (x₁ ⊞₂ x₂) x₃
    have := w342624 x₁ x₂
    linarith
  have w760390 := w679712 E w700099 m a (fun _ => E.P ^ e) T hν fa w173687
  have w192741 := w679712 E w700099 m b (fun _ => E.P ^ e) T hν fb w173687
  have hd : dist (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 X Y) ⊞₂ E.ℛ.w293067 s₀ _ Y ⊞₂ E.w158919 b (fun _ => E.P ^ e) T))
      (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.w293067 s₀ _ X ⊞₂
        E.w158919 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ (k + κ + 3))⁻¹ :=
    (hSt E w371426 m r e s₀ s₁ b X Y H T hν hr w795422 hs w052412 w081842 w793368 w315196 fb (m₁ _ rs₀) (m₁ _ rs₁)
      (fun z => m₁ _ (w744003 z)) w867829 w797707 w531711).1
  have hA := hR E w463963 m r e a₁ a₀ a X Y H T hν hr w795422 w659669 w545235 w399320 fa (m₂ _ w120427) (m₂ _ w801655)
    (fun z => m₂ _ (w425014 z)) w867829 w210527 w797707 w531711
  have hB := hR E w463963 m r e s₀ s₁ b X Y H T hν hr w795422 w081842 fs₁ w315196 fb (m₂ _ rs₀) (m₂ _ rs₁)
    (fun z => m₂ _ (w744003 z)) w867829 w210527 w797707 w531711
  have w284176 := hK E w530396 m r e a₁ a₀ s₁ s₀ a b X (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) T hν hr w795422 w659669 w399320
    w315196 w081842 fa fb w867829 w210527 w797707 hUV
  rw [w661912 (E.ℛ.w293067 s₁ _ (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4))) (E.ℛ.w293067 s₀ _ X)] at w284176
  have key := v113546 _ _ _ _ _ _ _ (2 * E.Z + E.Z ^ (κ + 1)) hd hA w284176 hB
    (w074350 _ _ _ (n1 _ _ _ w659669 w275999) (n1 _ _ _ w545235 w292639) w760390)
    (w074350 _ _ _ (n1 _ _ _ w315196 w259060) (n1 _ _ _ w081842 w275999) w192741)
    (w074350 _ _ _ (n1 _ _ _ w081842 w275999) (n1 _ _ _ w315196 w371077) w192741)
  have := w595755 w512847 k κ
  linarith

end w920300.w541013.w692382

end
