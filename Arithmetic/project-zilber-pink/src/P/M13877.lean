import P.M04160

set_option autoImplicit false
noncomputable section
namespace w581521.H.U
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval eval monomial)
open w810138.F (v343061)
open w810138.w527224 (w688599 w521768 v132842)
open scoped IntermediateField
open NumberField w581521.H.w933133 Classical
variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m m₀ : ℕ}

theorem w367014 (hB : w810138.w527224.w710439) {k : w870640} [NumberField k] {x : k} {A : ℕ} {H : ℝ} (w160042 : 0 < A) (h : Height.logHeight₁ x ≤ H)
    (x0 : x ≠ 0) (s : Finset ℕ) (hs : ∀ p ∈ s, w355143 k x A p) : ∑ p ∈ s, Real.log p ≤ H / A :=
  (le_div_iff₀' (Nat.cast_pos.2 w160042)).2 ((hB k x A s x0 fun p b => (hs p b).2).trans h)
def w565278 {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), O.valuation (p : ℂ) < 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
variable (loc : w001338) (hB : w810138.w527224.w710439) (hH : w810138.w527224.w064731) (z : w182391 C ζ) (w133764 : w170503 C) (G : w141995 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (w314287 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ w455416 G.x) (w582664 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ p₀))
  (E : w611616 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z w133764 w314287 e0 hΨ w582664 x0 n₀ hj E
theorem w485342 (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, w145762 Ψ N e a t → ∀ y (k : w870640) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : w377109 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → w261936 D U y → D.v547096 U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : w870640) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, w565278 (C.𝒯 3) (v343061 (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → v426013 (w056596 C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 w133764 w314287 e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨w582664 o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k _ η U N₀ v s pt g d A A' B hy w512593 w437290 hpr n0 hp h0 hb hd w160042 hc ⟨p₁, h₁⟩ hQ => ?_⟩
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

end w581521.H.U
