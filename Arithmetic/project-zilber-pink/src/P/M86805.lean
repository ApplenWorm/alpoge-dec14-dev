import P.M36306
import P.M32855

set_option autoImplicit false
noncomputable section
namespace w581521.H.U
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval eval monomial)
open w810138.F (v343061)
open w810138.w527224 (w688599 w521768 v132842)
open scoped IntermediateField
open NumberField w581521.H.w933133 Classical
open w399838.w293061 (w943200 v921748 w651823 v357555 w069654 w275473 w574175 w208724 w214441 w400815)
open w299695 (w633640 w579519 w689939 w848451)
attribute [local irreducible] w299695.E
variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m m₀ : ℕ}

section
variable (loc : w399838.w293061.w025473) (hB : w810138.w527224.w710439) (hH : w810138.w527224.w064731) (z : w182391 C ζ) (w133764 : w170503 C) (G : w141995 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (w314287 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ w455416 G.x) (w582664 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ p₀))
  (E : w611616 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m) {X : ℕ} (hX : w299695.w524132 X)
  (sz : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card < X) (fr : w651823 C ζ m₀ X)
include loc hB hH z w133764 w314287 e0 hΨ w582664 x0 n₀ hj E hX sz fr
theorem w245623 {c : ℕ} (w382967 : c = w299695.E 9 X) (t : Fin G.n → G.K) (w942729 : ∀ ψ ∈ Ψ, w943200 t (N * ψ) X) : ∀ a, w145762 Ψ N e a t → ∀ y (k : w870640) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : w377109 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → w261936 D U y → D.v547096 U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : w870640) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, w565278 (C.𝒯 3) (v343061 (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → v426013 (w056596 C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  intro a tow y k _ η U N₀ v s pt g d A A' B hy w512593 w437290 hpr n0 hp h0 hb hd w160042 hc ⟨p₁, h₁⟩ hQ
  have hL := loc D C ζ z m₀ G.n N e G.M X G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 w133764 w314287 e0 G.pos n₀
    (tow.1.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) (fun o => ⟨w582664 o, by rw [map_mul, map_natCast, hj]⟩)
    hX sz fr w942729
  rw [← w382967] at hL
  clear w382967 sz
  rw [add_mul _ 1 A, one_mul] at hc
  choose! pp O π vp w910977 w553975 mem w757149 ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (v343061 (C.θ 3) c₀ y) := fun o => by
    rw [v939105 pt (natCast_mem _ _) (G.w564880 o), v009364, hp]
  obtain ⟨T, hT, w744651⟩ := (C.base 3 three_pos dvd_rfl).1.model.w344779 y hy
  replace w744651 : ∀ c ∈ T, v343061 (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 w744651 c h) n0
  have w517552 : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (w582664 _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (w744651 c h) ((vb (some c)).symm.trans (by rw [q, v767216]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, w649985⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p ∈ s, (O p).valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ S := by
    have k : ∀ p ∈ s, (O p).valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
      fun p h => by
      rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun c b => by rw [← ord p h _ (w517552 c b), vb, map_mul, w910977 p h, one_mul]; rfl
    obtain ⟨c, b, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun q => ((w757149 p₁ h₁ T hT).trans_lt (w553975 p₁ h₁)).ne
      ((k p₁ h₁).trans ((congrArg _ q).trans (pow_zero _)))
    exact ⟨_, (Finset.sum_le_card_nsmul _ _ _ fun c b => (h0 _ (w517552 c b)).2.le).trans
      (Nat.mul_le_mul_right _ (T.card_le_univ.trans_eq (Fintype.card_fin _))), ⟨_, w517552 c b, q⟩, k⟩
  have i₁ := fun {ψ} (h : ψ ∈ Ψ) => Finset.mem_insert_of_mem (b := 0) h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (val pt ψ₁) (Nat.pos_of_ne_zero a₁)
  obtain ⟨k', _, le, w788783, rk⟩ := w235931 k (Polynomial.monic_X_pow_sub_C (MvPolynomial.X ()) a₁) (u := fun _ => val pt ψ₁)
    (fun _ => (hb _ (.inl (i₁ q₁))).1) (a := fun _ : Unit => w) fun _ => by simp [w059768, hw]
  rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_unit, pow_one] at rk
  replace rk := (rk.trans (Nat.mul_le_mul_left _ (h0 _ q₁).2.le)).trans hd
  lift w to k' using w788783 ()
  have w579066 : w ≠ 0 := by rintro rfl; exact (h0 _ q₁).1 (hw.symm.trans (zero_pow a₁))
  have w285451 : ∀ p ∈ s, (O p).valuation (π p) = (O p).valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have w798017 : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (v343061 (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have w298886 : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, v343061 (C.θ 3) c₀ y c := fun T => by simp [w798017]
  obtain ⟨H, w239445⟩ : ∃ H : ℝ, H = (d * g : ℕ) * (η + 1) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [w239445]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → Height.logHeight₁ (f b) ≤ H := fun b h =>
    ((hb b h).2 k' le _ (hf b h)).trans (by rw [w239445, Nat.cast_mul, mul_assoc]; gcongr)
  have hz : Height.logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), Height.logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (Height.zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have w042980 : ∀ {i j : ℕ}, i ≤ j → Height.logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [Height.logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := w641163 (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine v426013.v458903 (w355143 k' w A') (by positivity) le_rfl (fun s h => w367014 hB w160042 (w239445 ▸ hz) w579066 s fun p b => (h p b).2) fun s' _ h => .v122109 ?_
  obtain ⟨y', yz, w884323, w816662, w619415, -, w779952, w210734, w264725⟩ := v812463 E c₀ false w (f (G.ξ none)) (fun _ => w ^ S / ∏ c ∈ T, f (G.ξ (some c)))
    (fun _ c => f (G.ξ (some c))) (fun _ => 0) (fun T => if T ∈ C.𝒯 3 then (∏ c ∈ T, f (G.ξ (some c))) / w else 0)
    (Sum.elim (fun ψ => f ψ.1) fun i => f (t i) / w ^ a (t i))
  have hat : w588642 (w290239 E c₀ false) ζ (fun _ => y) fun i => y' i := ⟨by simp only [w884323, w798017]; rfl, fun j => ⟨hy, n0, fun c => by
    simp only [w619415, w798017]; rfl⟩⟩
  obtain ⟨σ, w660904⟩ : ∃ σ : G.K → Fin m, ∀ ψ ∈ insert 0 Ψ, y' (σ ψ) = f ψ :=
    ⟨fun ψ => if h : _ then E (.inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, h⟩)))))) else E (.inl true), fun ψ h => by simp only [dif_pos h, w210734]; rfl⟩
  have r1 := mul_nonneg (C.r 3).cast_nonneg H0
  have r2 := mul_nonneg A.cast_nonneg H0
  have w080042 := mul_nonneg (C.r 3 * A).cast_nonneg H0
  refine ⟨w290239 E c₀ false, fun _ => y, k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz], by omega,
    (w083503 hH (w264725 (Height.logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [Height.logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (w910292 _ _).trans (by linarith [w042980 S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [Height.logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(w910292 _ _).trans (by linarith [hP T]), by rw [Height.logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (w910292 _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), w042980 (h0 _ (tow.2.1 i)).2.le])⟩))).trans ?_, fun P w380002 => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [w619415, yz, w779952, if_pos h, mul_div_cancel₀ _ w579066]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' U N₀ P v s' _ tow rfl nofun hat (by omega) (by rwa [yz])
      w437290 hpr (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [w660904 _ (i₁ (tow.2.1 i)), yz, w210734, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ w579066)]) fun p b => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * (d * g)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
    rw [w239445]; push_cast; ring
  · simp only [w816662, w619415, yz]
    exact div_mul_cancel₀ _ fun q => Finset.prod_ne_zero_iff.2 w744651 ((w298886 T).symm.trans (congrArg Subtype.val q))
  · have := w921950 pt (fun ψ : ↥(insert 0 Ψ) => w727165 (hΨ _ ψ.2)) F
    rw [q, v767216] at this
    rw [map_zero, this]
    exact (MvPolynomial.comp_aeval_apply _ (algebraMap k' ℂ).toIntAlgHom F).trans
      (congrArg (aeval · F) (funext fun ψ => (congrArg Subtype.val (w660904 _ ψ.2)).trans (hf _ (.inl ψ.2))))
  · rw [w660904 _ (w582664 o), hf _ (.inl (w582664 o)), vb]
    cases o <;> simp [w884323, w619415, w798017]
  obtain ⟨b, nb⟩ := h p b
  have wp := (w559312 (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p b)
  have w247127 := (w285451 p b).ge.trans_lt (w553975 p b)
  have w393737 : ∀ ψ ∈ Ψ, (O p).valuation (f ψ) = (O p).valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, w285451 p b]
  obtain ⟨ϖ, -, w633333, w382937, w875373⟩ := w405995 _ (Nat.cast_ne_zero.2 (pp p b).ne_zero) wp
  obtain ⟨i, hi⟩ := w875373 w (((O p).valuation_le_one_iff _).1 w247127.le) w579066
  refine ⟨pp p b, wp, w264725 (fun x => (x : ℂ) ∈ O p) (zero_mem _) (((O p).valuation_le_one_iff _).1 w247127.le)
    (w798017 none ▸ w810138.w557246.w566179 _ z.1) (fun _ => ?_) (fun _ c => w798017 (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [w660904 _ (i₁ q), yz, ← map_pow, w810138.w557246.v930350, map_pow, map_pow]; exact w393737 ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((w559312 _ _ _).2 w247127).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb ⟨w579066, pp p b, _, ϖ, wp, w633333,
      hi.trans_le (pow_le_pow_right_of_le_one' w633333.le (by omega))⟩, w633333, w382937, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
  · rw [IntermediateField.coe_div, w298886, IntermediateField.coe_pow, map_div₀, map_pow, w649985 p b, w285451 p b]
    exact div_le_one_of_le₀ le_rfl zero_le
  · split_ifs with q
    · rw [IntermediateField.coe_div, w298886, map_div₀]
      exact div_le_one_of_le₀ ((w757149 p b T q).trans_eq (w285451 p b)) zero_le
    · simp
  · rcases Finset.mem_insert.1 ψ.2 with q | q
    · rw [Sum.elim_inl, hf _ (.inl ψ.2), q, v767216, map_zero]; exact zero_le
    · exact (w393737 _ q).trans_le (pow_le_one' w247127.le _)
  · rw [Sum.elim_inr, IntermediateField.coe_div, IntermediateField.coe_pow, map_div₀, map_pow, w393737 _ (tow.2.1 i)]
    exact div_le_one_of_le₀ le_rfl zero_le

theorem w926146 (w959335 : w399838.w293061.w839511) (al : w399838.w123946 X ζ) (w125775 : m ≤ X) (w631462 : ∀ ψ ∈ insert 0 Ψ, w943200 G.ξ ψ X)
    (tow : ∀ a, ∃ t : Fin G.n → G.K, w145762 Ψ N e a t ∧ ∀ ψ ∈ Ψ, w943200 t (N * ψ) X) : ∃ c ≤ w299695.E 12 X, ∀ y (k : w870640) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : w377109 G.x →+* ℂ),
    C.w231743 k y → C.v489348 k y η → w261936 D U y → D.v547096 U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, v343061 (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) < 1) →
    v426013 (w056596 C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  obtain ⟨c₁, e₁⟩ : ∃ c₁, c₁ = w299695.E 9 X := ⟨_, rfl⟩
  have w005232 := w245623 loc hB hH z w133764 G w314287 e0 hΨ w582664 x0 n₀ hj E hX sz fr e₁
  obtain ⟨a, a1, a0, ho, -, w397363⟩ := w959335 ζ X hX z.1 al
  have w400965 := G.pos
  obtain ⟨F, cF, hF⟩ : ∃ F : Finset G.K, Fintype.card F ≤ X ∧ ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, (Fintype.card_coe _).trans_le ((Finset.card_union_le _ _).trans ((add_le_add
      (Finset.card_insert_le _ _) Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))),
      fun b => by rw [Finset.mem_union]; simp⟩
  have w335949 : ∀ b : F, b.1 ∈ w377109 G.x ∧ w943200 G.ξ b.1 X := fun b => ((hF _).1 b.2).elim (fun h => ⟨w727165 (hΨ _ h), w631462 _ h⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.w564880 o, w275473 hX o⟩
  obtain ⟨M, M0, w064955, hM⟩ : ∃ M : ℕ, 0 < M ∧ M ≤ 1 ∧ ∀ b : F, w943200 G.ξ (M * b.1) X :=
    ⟨1, one_pos, le_rfl, fun b => by rw [Nat.cast_one, one_mul]; exact (w335949 b).2⟩
  obtain ⟨q, hq, w022064⟩ := w208724 hX cF hM
  have w590009 : w299695.E 1 X ≤ c₁ := e₁ ▸ w848451 (by omega) X
  generalize w299695.E 1 X = Y at hq w590009
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨c, w766565, hc⟩ : ∃ c, c + c₁ ≤ w299695.E 12 X ∧ ∀ P, 2 ≤ P → (fun d => (fun A => m * ((C.r 3 + 1) * (A + 1) * (d * A * g)) + d * A +
      (C.r 3 + 1) * A + w129223 (A ^ Ψ.card) (d * A * g) P + (A ^ Ψ.card + (c₁ + (M * G.M + 1)))) (w129223 Ψ.card (d * g) P))
        (P * a * Y ^ Fintype.card F) ≤ P ^ c := by
    have w778853 : X ≤ c₁ := e₁ ▸ w633640 9 X
    have h₁ := hX.mono w778853
    replace a1 : a ≤ c₁ := a1.trans (e₁ ▸ w848451 (by omega) X)
    have w247127 : Y ^ Fintype.card F ≤ w299695.E 1 c₁ := v357555 h₁
    have w187560 : g ≤ w299695.E 1 c₁ := by rw [hg]; exact v357555 h₁
    have w850106 : c₁ + (M * G.M + 1) ≤ w299695.E 1 c₁ := v357555 h₁
    have hW := h₁.E 1
    have w392929 := (w633640 1 c₁).trans (w633640 1 _)
    have w705478 : w299695.E 1 (w299695.E 1 c₁) + c₁ ≤ w299695.E 12 X := le_trans (v357555 (hW.E 1)) (by rw [e₁, w579519, w579519, w579519])
    generalize w299695.E 1 c₁ = W at w247127 w187560 w850106 w705478 hW
    have w544015 := w069654 hW
    have pd := ((v921748.v011996 (X := W)).mul (.const a)).mul (.const (Y ^ Fintype.card F))
    have w605533 := fun {j j' n d} (n' : v921748 j W n) (d' : v921748 j' W d) => show v921748 _ W (fun P => w129223 (n P) (d P) P) from
      (((v921748.const 2).mul .v011996).mul (n'.mul d')).add (.const 1)
    have w191004 := w605533 (.const Ψ.card) (pd.mul (.const g))
    have pr := v921748.const (X := W) (C.r 3 + 1)
    exact ⟨_, w705478, ((((((v921748.const m).mul ((pr.mul (w191004.add (.const 1))).mul ((pd.mul w191004).mul (.const g)))).add (pd.mul w191004)).add
      (pr.mul w191004)).add (w605533 (w191004.pow Ψ.card) ((pd.mul w191004).mul (.const g)))).add ((w191004.pow Ψ.card).add
        (.const (c₁ + (M * G.M + 1))))).ex hW⟩
  refine ⟨c + c₁, w766565, fun y k η U N₀ v P s pt w660186 hs w437290 hpr w260135 hk n0 hp h0 hQ => ?_⟩
  clear w766565 e₁ sz
  replace hc := (hc P w260135).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have := w660186.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  have w512593 := hs.1
  have w229605 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace w022064 : ∀ b : F, q.eval₂ (w059768 fun o : Option _ => o.elim ζ (v343061 (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := w068517.w536944 pt G.w564880 (mul_mem (natCast_mem _ M) (w335949 b).1) (w022064 b)
    rwa [funext hp, v939105 pt (natCast_mem _ M) (w335949 b).1, v009364] at this
  obtain ⟨k₀, _, l₀, w973183, r₀⟩ := w397363 k
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := w235931 k₀ hq.1 (Option.forall.2 ⟨w973183, fun c => l₀ (w660186.2.2.2 c c₀)⟩) w022064
  replace r₁ := r₁.trans (Nat.mul_le_mul (r₀.trans (Nat.mul_le_mul_right a hk)) (Nat.pow_le_pow_left hq.2.1 _))
  generalize P * a * Y ^ Fintype.card F = d at hc r₁
  obtain ⟨t, w420966, t0, t1, t2⟩ := v790030 hs n0
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : w870640) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ w229605] at i
    have l := le_add_of_nonneg_right (a := η) a.cast_nonneg
    obtain ⟨u1, w780697⟩ := w432456 hq (w512593.trans l) t0 (w022064 ⟨b, (hF b).2 h⟩) (t1.mono l) (Option.forall.2 ⟨t1.mul ho, fun c => (t2 c).mono l⟩)
    have w991243 : w027524 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    have u4 : ((Y + 1 : ℕ) : ℝ) * (η + a + 1) + M ≤ g * (η + 1) := by
      rw [hg]; push_cast
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ Y + 1 by positivity) a.cast_nonneg) w512593, mul_nonneg M.cast_nonneg w512593]
    exact ⟨i, fun k' _ le x e => w514559 x (mul_mem (pow_mem (le (l₁ (l₀ w420966))) Y) (natCast_mem k' M)) (mul_ne_zero (pow_ne_zero Y t0) w229605)
      ((u1.mul w991243).mono u4) (by rw [e, mul_assoc]; exact w780697.mono ((le_add_of_nonneg_right M.cast_nonneg).trans u4))⟩
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have w085608 : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have w747348 := w755921 (n := Ψ.card) (d := d * g) w512593 w260135 (A := w129223 _ _ P) rfl
  have w160042 : 0 < w129223 Ψ.card (d * g) P := Nat.succ_pos _
  generalize w129223 Ψ.card (d * g) P = A at hc w747348 w160042
  have w583709 := w755921 (n := A ^ Ψ.card) (d := d * A * g) w512593 w260135 (A := w129223 _ _ P) rfl
  have A1 : 0 < w129223 (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize w129223 (A ^ Ψ.card) (d * A * g) P = A' at hc w583709 A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (v426013.v458903 (· ∣ M * G.M) (M * G.M).cast_nonneg (by positivity)
    (fun s h => w262382 (Nat.mul_pos M0 G.pos) s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s₁ _ h₁ =>
    v426013.v458903 (fun p => ∃ ψ, w355143 k₁ (f ψ) A p) (b := (η / P + 1) / 2) (b' := (η / P + 1) / 2) (n := B) (by positivity) (by positivity)
      (fun s h => (v738330 (fun ψ => w355143 k₁ (f ψ) A) (fun _ => (d * g : ℕ) * (η + 1) / A) s (fun p b => (h p b).2) fun ψ => w367014 hB w160042
        (((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)).trans (by rw [Nat.cast_mul, mul_assoc]; gcongr))
        (w085608 ψ)).trans (by simpa using w747348)) fun s₂ _ h₂ => (v426013.w240502 (ι := Ψ → Fin A) (n := 1) (b := (d * A * g : ℕ) * (η + 1) / A' + 0)
      (fun a => w565278 (C.𝒯 3) (v343061 (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun p b => ?_) fun a s ne h => ?_).mono
      (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa using w583709)).mono (fun _ => id) le_rfl ?_
  · obtain ⟨b, nb⟩ := h₂ p b
    obtain ⟨b, nd⟩ := h₁ p b
    obtain ⟨pp, O, vp, mem, w757149⟩ := hQ p b
    have wp := (w559312 (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, w553975, w382937, w875373⟩ := w405995 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => w875373 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (w034976.1 (w925199.2 ⟨q, hq.1, w022064 ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨w810138.w557246.w566179 O z.1, mem⟩))
      rwa [map_mul, w867645 O vp pp fun h => nd (h.mul_right _), one_mul, O.valuation_le_one_iff, ← hf] at this) (w085608 ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, w085608 ψ, pp, _, π, wp, w553975, (hj ψ).trans_le (pow_le_pow_right_of_le_one' w553975.le c)⟩⟩,
      pp, O, π, vp, w867645 O vp pp fun h => nd (h.mul_left _), (w559312 _ O π).1 w553975, mem, fun T h => (w042375 _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (w660186.2.2.2 c c₀))⟩ π).1 (w382937 _ ((w559312 _ O _).2 (w757149 T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, w810138.w557246.v930350, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, w731930, w942729⟩ := tow (ex a)
    exact (w005232 t w942729 _ w731930 y k₁ η U N₀ v s pt g _ A A' B w660186.1 w512593 w437290 hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono w512593 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

theorem _root_.w399838.w293061.w764216 : w399838.w293061.w846295 := by
  intro w986238 _ _ w938749 mono w959335 free loc hB hH D C ζ z m₀ R w684624 w566685 w133764
  have fr := free D C ζ z m₀ R w684624 w566685
  have w588463 := w214441 3 R
  have w325207 : w399838.A 3 (w399838.A 3 R) ≤ w399838.A 9 R := (w214441 3 _).trans_eq (by rw [w400815, w400815])
  generalize w399838.A 3 R = R₁ at fr w588463 w325207
  have h₁ : w299695.w524132 R₁ := le_trans w684624.1 w588463
  have rR := w684624.2.1.trans w588463
  obtain ⟨Y, w679729⟩ : ∃ Y, Y = w299695.E (20 * R₁ + 20) (w299695.E ((20 * R₁ + 20 + R₁ + 9) * (R₁ + 1)) R₁) := ⟨_, rfl⟩
  have w513344 : R₁ ≤ Y := w679729 ▸ (w633640 _ _).trans (w633640 _ _)
  have hY := h₁.mono w513344
  have top : w299695.E 15 Y ≤ w399838.A 9 R := le_trans (by rw [w679729, w579519, w579519]; exact w986238 _ R₁ h₁ (v357555 h₁)) w325207
  obtain ⟨m, em⟩ : ∃ m, m = w299695.E 1 Y := ⟨_, rfl⟩
  have w910918 : Y ≤ m := em ▸ w633640 1 Y
  have hm := hY.mono w910918
  obtain ⟨c, w382967⟩ : ∃ c, c = w299695.E 12 m := ⟨_, rfl⟩
  have w871141 : m ≤ c := w382967 ▸ w633640 12 m
  obtain ⟨d, w685942, hd⟩ : ∃ d, d + c ≤ w399838.A 9 R ∧ ∀ P, 2 ≤ P → (C.r 3 + 1) * ((C.r 3 + 1) * P) ^ c ≤ P ^ d := by
    have := w633640 1 c
    exact ⟨w299695.E 1 c, le_trans (v357555 ((hm.mono w871141).E 1)) (le_trans (by rw [w382967, em, w579519, w579519, w579519]) top),
      ((v921748.const (X := c) (C.r 3 + 1)).mul (((v921748.const (C.r 3 + 1)).mul .v011996).pow c)).ex (hm.mono w871141)⟩
  refine ⟨m, d + c, by omega, w685942, fun y k η U N₀ P v 𝒬 w660186 hs w437290 hpr w260135 hk hQ => ?_⟩
  replace hd := (hd P w260135).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have w512593 := hs.1
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  refine (v426013.w240502 (W := w056596 C ζ m₀ m (d + c) B η y v) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ p => C.θ 3 y c₀ ≠ 0 ∧ p.Prime ∧ ∃ O : ValuationSubring ℂ,
      O.valuation (p : ℂ) < 1 ∧ (∀ c, v343061 (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun p b => ?_) fun c₀ s ⟨p, b⟩ g => ?_).mono (fun _ => id) (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨pp, O, vp, w757149, -⟩ := hQ p b
    obtain ⟨c₀, a1, a2, a3⟩ := w757149.2 nofun
    exact ⟨c₀, a2, pp, O, vp, a1, a3⟩
  · obtain ⟨G, pt, X, w253382, w933439, nR, q⟩ := w938749 _ (fun o : Option _ => o.elim ζ (v343061 (C.θ 3) c₀ y)) (20 * R₁ + 20) R₁ h₁
      (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨p₀, x0, n₀, hj⟩ := w399838.w293061.w603415 w684624 (w588463.trans w253382) q Function.injective_id w660186.1 (g p b).1 fun _ => rfl
    obtain ⟨Ψ, N, e, sub, w314287, e0, w966260, w791086, c1, hΨ, tow⟩ := mono G.n G.K G.x ((Finset.univ.image fun o => G.M * G.ξ o).erase 0) X _
      (h₁.mono w253382) q.le.1 (w848451 (show 20 * G.n + 20 ≤ 20 * R₁ + 20 by omega) X) G.bas.1 (Finset.card_erase_le.trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))) fun φ h => by
      obtain ⟨a, h⟩ := Finset.mem_erase.1 h
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨a, q.int o⟩
    have l1 : w299695.E (20 * R₁ + 20) X ≤ Y := w679729 ▸ w689939 _ w933439
    have w702372 := (w633640 _ X).trans l1
    have w064955 := q.le.2
    have ci := Finset.card_insert_le 0 Ψ
    have s1 : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card + 1 ≤ w299695.E 1 Y := v357555 hY
    have s2 : 2 + (2 + (2 * C.r 3 + (C.r 3 + (2 ^ C.r 3 + (Ψ.card + 1 + G.n))))) ≤ w299695.E 1 Y := v357555 hY
    rw [← em] at s1 s2
    obtain ⟨c', l, hcc⟩ := w926146 (m := m) loc hB hH z w133764 G w314287 e0 ((Finset.forall_mem_insert _ _ _).2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2.v703851⟩)
      (fun o => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2
        ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩))) x0 n₀ hj (Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset, Fintype.card_coe]
          omega)).some hm s1 (fr.mono (w513344.trans w910918)) w959335 (w399838.w293061.w758391 w684624.2.2.1 (by omega)) le_rfl
      ((Finset.forall_mem_insert _ _ _).2 ⟨w574175 hm, fun ψ h => em ▸ ((hΨ ψ h).2.mono l1).v159054 hY (by rw [Fintype.card_fin]; omega)
        fun i => (q.w455305 i).mono w702372⟩) fun a => (tow a).imp fun t h => ⟨h.1, fun ψ u => (h.2 ψ u).mono (l1.trans w910918)⟩
    rw [← w382967] at l
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc y k η U N₀ v _ s pt w660186 hs w437290 hpr (w260135.trans PP) (hk.trans PP) (g p b).1 q.ev
      (fun ψ h u => (hΨ ψ h).1 (q.w938749 ψ (hΨ ψ h).2 u)) fun p b => (g p b).2).mono (fun _ h => h.mono w512593 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg w512593 P0.le]

end w581521.H.U
