import P.M93949

set_option autoImplicit false
noncomputable section
namespace w581521.H.U.w310518
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval)
open w810138.F (v343061)
open w810138.w527224 (w521768)
open w228282.w642562 (ht w654877)
open w175273.R (v921748)
open NumberField w581521.H.w933133 Height Module Classical
variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m m₀ : ℕ}

theorem w737182 {k : w870640} {x π : k} {A : ℕ} {O : ValuationSubring ℂ} (a : (O.comap (algebraMap k ℂ)).valuation π < 1)
    (b : (O.comap (algebraMap k ℂ)).valuation x ≤ (O.comap (algebraMap k ℂ)).valuation π ^ A) : w886707 k x A O :=
  ⟨π, (w559312 _ _ _).1 a, by rwa [← map_pow, w042375, map_pow, map_pow] at b⟩
def w565278 {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) : v921748 := fun O =>
  ∃ π : ℂ, O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
section
variable (loc : w175273.R.w001338) (wt : w228282.w642562.w930260) (z : w182391 C ζ) (G : w141995 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (w314287 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ w455416 G.x) (w582664 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ p₀))
  (E : w611616 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc wt z w314287 e0 hΨ w582664 x0 n₀ hj E
theorem w485342 (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, w145762 Ψ N e a t → ∀ y (k₀ k : w870640) [NumberField k₀] [NumberField k] (η : ℝ) (s : v921748)
    (pt : w377109 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → k₀ ≤ k → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : w870640) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1))) → finrank ℚ k * A ≤ d * finrank ℚ k₀ → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * g) + d + (C.r 3 + 1) * A + A' + c ≤ B → (∃ O, s O) →
    (∀ p, s p → w565278 (C.𝒯 3) (v343061 (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → v426013 k₀ (w056596 C ζ m₀ m c B η k₀ y) 1 (d * (g * (η + 1)) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 w314287 e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨w582664 o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k₀ k _ _ η s pt g d A A' B hy w512593 l₀ n0 hp h0 hb hd w160042 hc ⟨p₁, h₁⟩ hQ => ?_⟩
  rw [add_mul _ 1 A, one_mul] at hc
  choose! π w910977 w553975 mem w757149 ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (v343061 (C.θ 3) c₀ y) := fun o => by
    rw [v939105 pt (natCast_mem _ _) (G.w564880 o), v009364, hp]
  obtain ⟨T, hT, w744651⟩ := (C.base 3 three_pos dvd_rfl).1.model.w344779 y hy
  replace w744651 : ∀ c ∈ T, v343061 (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 w744651 c h) n0
  have w517552 : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (w582664 _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (w744651 c h) ((vb (some c)).symm.trans (by rw [q, v767216]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, w649985⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p, s p → p.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) = p.valuation (π p) ^ S := by
    have k : ∀ p, s p → p.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) = p.valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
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
  have w285451 : ∀ p, s p → p.valuation (π p) = p.valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have w798017 : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (v343061 (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have w298886 : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, v343061 (C.θ 3) c₀ y c := fun T => by simp [w798017]
  obtain ⟨H, w239445⟩ : ∃ H : ℝ, H = finrank ℚ k' * (g * (η + 1)) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [w239445]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → logHeight₁ (f b) ≤ H := fun b h =>
    w239445 ▸ (hb b h).2 k' le _ (hf b h)
  have hz : logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have w042980 : ∀ {i j : ℕ}, i ≤ j → logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := w641163 (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine v426013.v458903 wt (w641148 wt (l₀.trans le) rk w160042 w579066 (w239445 ▸ hz)) (.v122109 wt ?_)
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
  refine ⟨w290239 E c₀ false, fun _ => y, k', ‹_›, y', l₀.trans le, rfl, hat, by rwa [yz], rk.trans (Nat.mul_le_mul_right _ (by omega)),
    w161048 (w264725 (logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (w910292 _ _).trans (by linarith [w042980 S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(w910292 _ _).trans (by linarith [hP T]), by rw [logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (w910292 _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), w042980 (h0 _ (tow.2.1 i)).2.le])⟩)) ?_, fun P w380002 => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [w619415, yz, w779952, if_pos h, mul_div_cancel₀ _ w579066]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' P _ tow rfl nofun hat (by omega) (by rwa [yz])
      (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [w660904 _ (i₁ (tow.2.1 i)), yz, w210734, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ w579066)]) fun p ⟨b, nb⟩ => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * g) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) v778051.le)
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
  have w247127 := (w285451 p b).ge.trans_lt (w553975 p b)
  have w393737 : ∀ ψ ∈ Ψ, p.valuation (f ψ) = p.valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, w285451 p b]
  obtain ⟨ϖ, -, w633333, w382937, w875373⟩ := w405995 _ w579066 ((w559312 (algebraMap k' ℂ) p w).2 w247127)
  obtain ⟨i, hi⟩ := w875373 w ((p.valuation_le_one_iff _).1 w247127.le) w579066
  refine ⟨w264725 (fun x => (x : ℂ) ∈ p) (zero_mem _) ((p.valuation_le_one_iff _).1 w247127.le)
    (w798017 none ▸ w810138.w557246.w566179 _ z.1) (fun _ => ?_) (fun _ c => w798017 (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [w660904 _ (i₁ q), yz, ← map_pow, w810138.w557246.v930350, map_pow, map_pow]; exact w393737 ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((w559312 _ _ _).2 w247127).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb (w737182 w633333
      (hi.trans_le (pow_le_pow_right_of_le_one' w633333.le (by omega)))), w633333, w382937, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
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

theorem w705567 (tow : ∀ a, ∃ t : Fin G.n → G.K, w145762 Ψ N e a t) : ∃ c : ℕ, ∀ y (k : w870640) [NumberField k] η (P : ℕ) (s : v921748) (pt : w377109 G.x →+* ℂ),
    C.w231743 k y → 0 ≤ η → (∀ c, w448691 η (v343061 (C.θ 3) c₀ y c)) → 2 ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ O, s O → (∀ c, v343061 (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) < 1) →
    v426013 k (w056596 C ζ m₀ m c (P ^ c) η k y) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl w005232 using w485342 (m₀ := m₀) loc wt z G w314287 e0 hΨ w582664 x0 n₀ hj E
  obtain ⟨a, a0, ho, -, w397363⟩ := zeta z.1
  obtain ⟨F, hF⟩ : ∃ F : Finset G.K, ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, fun b => by rw [Finset.mem_union]; simp⟩
  have w959722 : ∀ i, G.x i ∈ w377109 G.ξ := fun i => by
    obtain ⟨f, h⟩ := G.w455305 i
    have := mul_mem (w058158 G.ξ (G.M : ℚ)⁻¹) (h ▸ w713358 (w377109 G.ξ) (w113124 _) f : (G.M : G.K) * G.x i ∈ w377109 G.ξ)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this
  have w335949 : ∀ b : F, b.1 ∈ w377109 G.x ∧ b.1 ∈ w377109 G.ξ := fun b => ((hF _).1 b.2).elim (fun h => ⟨w727165 (hΨ _ h), w930654 w959722 (hΨ _ h)⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.w564880 o, w113124 _ o⟩
  obtain ⟨M, M0, hM⟩ := w984189 (ι := F) Finset.univ (w455416 G.ξ) fun b => w783022 (w335949 b).2
  obtain ⟨q, Y, hq, w022064⟩ := w354424 fun b : F => hM b (Finset.mem_univ b)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, ∀ t, (∀ i, t i ∈ Ψ) → cl t ≤ c₁ :=
    ⟨(Fintype.piFinset fun _ => Ψ).sup cl, fun t h => Finset.le_sup (Fintype.mem_piFinset.2 h)⟩
  obtain ⟨g₁, hg₁⟩ := w098450 hq.1
  obtain ⟨g, hg⟩ : ∃ g, g = g₁ * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a * Y ^ Fintype.card F := ⟨_, rfl⟩
  have pd := w810138.w527224.w456837.w497977.const d
  have w605533 : ∀ {n d}, w810138.w527224.w456837.w497977 n → w810138.w527224.w456837.w497977 d → w810138.w527224.w456837.w497977 fun P => w129223 (n P) (d P) P := fun n d =>
    (((w810138.w527224.w456837.w497977.const 2).mul .v011996).mul (n.mul d)).add (.const 1)
  have w191004 := w605533 (.const Ψ.card) (pd.mul (.const g))
  have pr := w810138.w527224.w456837.w497977.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((w810138.w527224.w456837.w497977.const m).mul ((pr.mul (w191004.add (.const 1))).mul (.const g))).add (pd.mul w191004)).add
    (pr.mul w191004)).add (w605533 (w191004.pow Ψ.card) ((pd.mul w191004).mul (.const g)))).add ((w191004.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k _ η P s pt w660186 w512593 hs w260135 n0 hp h0 hQ => ?_⟩
  replace hc := (hc P w260135).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have w229605 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace w022064 : ∀ b : F, q.eval₂ (w059768 fun o : Option _ => o.elim ζ (v343061 (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := w068517.w536944 pt G.w564880 (mul_mem (natCast_mem _ M) (w335949 b).1) (w022064 b)
    rwa [funext hp, v939105 pt (natCast_mem _ M) (w335949 b).1, v009364] at this
  obtain ⟨k₀, _, l₀, w973183, r₀⟩ := w397363 k
  have w273140 : ∀ o : Option _, o.elim ζ (v343061 (C.θ 3) c₀ y) ∈ k₀ := Option.forall.2 ⟨w973183, fun c => l₀ (w660186.2.2.2 c c₀)⟩
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := w235931 k₀ hq.1 w273140 w022064
  replace r₁ : finrank ℚ k₁ ≤ d * finrank ℚ k :=
    (r₁.trans (Nat.mul_le_mul r₀ (Nat.pow_le_pow_left hq.2.1 _))).trans_eq (by rw [hd]; ring)
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : w870640) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ w229605] at i
    have w991243 : w027524 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    refine ⟨i, fun k' _ le x e => ?_⟩
    have d0 := (v778051 (k := k')).le
    have d1 := mul_nonneg d0 w512593
    have d2 := mul_nonneg d0 a.cast_nonneg
    have d3 := mul_nonneg d2 w512593
    have u1 := hg₁ k' (fun o => ⟨_, le (l₁ (w273140 o))⟩) (M * x) (finrank ℚ k' * ((a + 1) * (η + 1))) (by linarith) (Option.forall.2
      ⟨(w514559 _ (one_mem _) one_ne_zero (w065095.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith),
        fun c => (hs c k' _ rfl).trans (by linarith)⟩) ((map_eq_zero _).1 ((v768625 (algebraMap k' ℂ)).symm.trans (by
          rw [map_mul, map_natCast, show algebraMap k' ℂ x = val pt b from e]; exact w022064 ⟨b, (hF b).2 h⟩)))
    have w780697 := w514559 (M : k') (one_mem _) one_ne_zero (w065095.mono M.cast_nonneg) (by simpa using w991243)
    have u4 := w910292 (M * x) M
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')] at u4
    rw [hg]; push_cast
    linarith [mul_nonneg d1 M.cast_nonneg]
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have w085608 : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have w747348 := w755921 (n := Ψ.card) (d := d * g) w512593 w260135 (A := w129223 _ _ P) rfl
  have w160042 : 0 < w129223 Ψ.card (d * g) P := Nat.succ_pos _
  generalize w129223 Ψ.card (d * g) P = A at hc w747348 w160042
  have w583709 := w755921 (n := A ^ Ψ.card) (d := d * A * g) w512593 w260135 (A := w129223 _ _ P) rfl
  have A1 : 0 < w129223 (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize w129223 (A ^ Ψ.card) (d * A * g) P = A' at hc w583709 A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (v426013.v458903 wt (w613431 wt (Nat.mul_pos M0 G.pos)) (v426013.v458903 wt (R := fun O => ∃ ψ, w886707 k₁ (f ψ) A O) (b := (η / P + 1) / 2)
    (b' := (η / P + 1) / 2) (n := B) (w322135 ((wt k).1 Ψ Finset.univ (fun ψ => w886707 k₁ (f ψ) A) (fun _ => d * (g * (η + 1)) / A) _
      (fun ψ _ => w641148 wt (l₀.trans l₁) r₁ w160042 (w085608 ψ) ((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)))
      fun O _ h => h.imp fun ψ b => ⟨Finset.mem_univ ψ, b⟩) (fun _ => id) (by simpa [mul_assoc] using w747348))
    ((v426013.v005054 wt (ι := Ψ → Fin A) (n := 1) (b := (d * A : ℕ) * (g * (η + 1)) / A' + 0)
      (fun a => w565278 (C.𝒯 3) (v343061 (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun O ⟨p, pp, vp⟩ ⟨⟨b, nd⟩, nb⟩ => ?_)
      fun a ne => ?_).mono (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa [mul_assoc] using w583709)))).mono
    (fun _ => id) le_rfl ?_
  rotate_right
  · obtain ⟨mem, w757149⟩ := hQ O b
    have wp := (w559312 (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, w553975, w382937, w875373⟩ := w405995 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => w875373 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (w034976.1 (w925199.2 ⟨q, hq.1, w022064 ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨w810138.w557246.w566179 O z.1, mem⟩))
      rwa [map_mul, w068517.w709757 (dvd_mul_right _ _) (v791575 nd), one_mul, O.valuation_le_one_iff, ← hf] at this) (w085608 ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, w737182 w553975 ((hj ψ).trans_le (pow_le_pow_right_of_le_one' w553975.le c))⟩⟩,
      π, w068517.w709757 (dvd_mul_left _ _) (v791575 nd), (w559312 _ O π).1 w553975, mem, fun T h => (w042375 _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (w660186.2.2.2 c c₀))⟩ π).1 (w382937 _ ((w559312 _ O _).2 (w757149 T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, w810138.w557246.v930350, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, w731930⟩ := tow (ex a)
    have := hc₁ t w731930.2.1
    exact (w005232 t _ w731930 y k k₁ η _ pt g _ A A' B w660186.1 w512593 (l₀.trans l₁) n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb ((Nat.mul_le_mul_right A r₁).trans_eq (mul_right_comm _ _ _)) A1 (by omega) ne fun _ => id).mono (fun _ h => h.mono w512593 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

theorem _root_.w175273.R.w764216 (w853816 : w273120) (eqn : w666396) (mono : w550691) : w175273.R.w846295 := by
  intro wt hh loc D C ζ z m₀
  choose Ψ N e h w314287 e0 hΨ w582664 tow h0 nz using w996675 mono (κ := Option (Fin (C.r 3)))
  choose ℒ fin gen w511153 using fun c₀ => w566256 w853816 z.1 none
    {s | ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ s = fun o : Option _ => o.elim ζ (v343061 (C.θ 3) c₀ x)} (by rintro _ ⟨_, _, _, rfl⟩; rfl) h h0
  have off : ∀ c₀, ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → w932892 C (v343061 (C.θ 3) c₀ x) := fun c₀ x a b =>
    ((C.base 3 three_pos dvd_rfl).1.model.w344779 x a).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 t.2 c d) b⟩
  let ι := {i : Fin (C.r 3) × w141995 (Option (Fin (C.r 3))) | i.2 ∈ ℒ i.1 ∧ w932892 C fun c => i.2.j (i.2.ξ (some c))}
  have : Finite ι := ((Set.finite_univ.prod (Set.finite_iUnion fin)).subset fun i a => ⟨trivial, Set.mem_iUnion.2 ⟨_, a.1⟩⟩).to_subtype
  choose p₀ x0 n₀ hj using fun i : ι => show ∃ p ∈ D.X, C.θ 3 p i.1.1 ≠ 0 ∧ ∀ o, i.1.2.j (i.1.2.ξ o) = o.elim ζ (v343061 (C.θ 3) i.1.1 p) by
    obtain ⟨⟨c₀, G⟩, a, b⟩ := i
    obtain ⟨𝓔, q⟩ := eqn D C ζ z c₀
    obtain ⟨g1, g2⟩ := gen c₀ G a
    obtain ⟨p, p1, p2, w042049⟩ := (q _ b).1 fun f c => by
      have := congrArg G.j.toIntAlgHom (g2 f (by rintro _ ⟨x, d, d', rfl⟩; exact (q _ (off _ x d d')).2 ⟨x, d, d', rfl⟩ f c))
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      rw [← this]
      exact congrArg (aeval · f) (funext fun o => by cases o; exacts [g1.symm, rfl])
    exact ⟨p, p1, p2, Option.forall.2 ⟨g1, fun c => (congrFun w042049 c).symm⟩⟩
  obtain ⟨m, hm⟩ := Finite.bddAbove_range fun i : ι => Fintype.card (w611616 (C.r 3) (↥(insert 0 (Ψ i.1.2)) ⊕ Fin i.1.2.n))
  choose cc hcc using fun i : ι => w705567 (m := m) (m₀ := m₀) loc wt z i.1.2 (w314287 _) (e0 _) (hΨ _) (w582664 _) (x0 i) (n₀ i) (hj i)
    (Function.Embedding.nonempty_of_card_le ((hm ⟨i, rfl⟩).trans_eq (Fintype.card_fin m).symm)).some (tow _)
  obtain ⟨c, hc⟩ := Finite.bddAbove_range cc
  obtain ⟨d, hd⟩ := (w810138.w527224.w456837.w497977.const (C.r 3 + 1)).mul (((w810138.w527224.w456837.w497977.const (C.r 3 + 1)).mul .v011996).pow c)
  refine ⟨m, d + c, fun y y' k _ ξ P w322294 _ w260135 => ?_⟩
  have w660186 := w322294.1
  have hs := fun c₀ c => w761352 hh w322294 c₀ c (.refl ℂ)
  replace hd := (hd P w260135).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have w512593 := w463965 ξ
  generalize ht ξ = η at hs w512593 ⊢
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  suffices key : v426013 k (w056596 C ζ m₀ m (d + c) B η k y) B (η / P + B) (w839332 C y) from
    let ⟨F, f1, f2, w207706⟩ := key; ⟨F, f1, w322135 f2 (fun O b => ⟨b.1.2 nofun, b.2.2⟩) le_rfl, w207706⟩
  refine (v426013.v005054 wt (W := w056596 C ζ m₀ m (d + c) B η k y) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ O => C.θ 3 y c₀ ≠ 0 ∧
      (∀ c, v343061 (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun O _ ⟨c₀, a1, a2, a3⟩ => ⟨c₀, a2, a1, a3⟩) fun c₀ ⟨_, n0, _⟩ => ?_).mono (fun _ => id)
    (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨G, a1, a2, pt, a3⟩ := w511153 c₀ _ ⟨y, w660186.1, n0, rfl⟩
    have o : w932892 C fun c => G.j (G.ξ (some c)) := (off c₀ y w660186.1 n0).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      (map_ne_zero G.j).2 fun q => Finset.prod_ne_zero_iff.1 t.2 c d ((a3 (some c)).symm.trans (by rw [q, v767216]))⟩
    have l := hc ⟨⟨(c₀, G), a1, o⟩, rfl⟩
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc ⟨(c₀, G), a1, o⟩ y k η _ _ pt w660186 w512593 (hs c₀) (w260135.trans PP) n0 a3
      (nz G pt (by rwa [funext a3])) fun p b => b.2).mono (fun _ h => h.mono w512593 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg w512593 P0.le]

end w581521.H.U.w310518
