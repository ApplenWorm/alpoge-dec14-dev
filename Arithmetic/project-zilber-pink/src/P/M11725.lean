import P.M76941
import P.M07087
import P.M36306

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.H.U.w310518
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval)
open w810138.F (v343061)
open w810138.w527224 (w521768)
open w228282.w642562 (ht w654877)
open w175273.R (v921748)
open NumberField w581521.H.w933133 Height Module Classical
open w399838.w293061 (w943200 w651823 v357555 w069654 w275473 w574175 w208724 w214441 w400815)
open w299695 (w633640 w579519 w689939 w848451)
attribute [local irreducible] w299695.E
variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m m₀ : ℕ}
theorem w997253 {κ : Type} [Fintype κ] {f : MvPolynomial κ ℤ} {Y : ℕ} (p : w418758 f Y (2 ^ Y)) (k : w870640) [NumberField k] (u : κ → k) (H : ℝ)
    (d : (finrank ℚ k : ℝ) ≤ H) (h : ∀ c, logHeight₁ (u c) ≤ H) :
    logHeight₁ (aeval u f) ≤ ((Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) : ℕ) * H := by
  obtain ⟨p1, p2⟩ := w810138.w250134.w172155.v527400 κ f Y _ p
  have H0 := (v778051.trans_le d).le
  have w942729 : ∀ {ι : Type} (x : ι → k) (g : ℝ) (s : Finset ι), (∀ i ∈ s, logHeight₁ (x i) ≤ g) →
      logHeight₁ (∑ i ∈ s, x i) ≤ s.card * (g + H) ∧ logHeight₁ (∏ i ∈ s, x i) ≤ s.card * g := fun x g s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s m ih =>
      intro w
      obtain ⟨w674330, w399631⟩ := ih fun i c => w i (Finset.mem_cons_of_mem c)
      have := w a (Finset.mem_cons_self a s)
      rw [Finset.sum_cons, Finset.prod_cons, Finset.card_cons]
      push_cast
      exact ⟨by linarith [w081924 d (x a) (∑ i ∈ s, x i)], by linarith [logHeight₁_mul_le (x a) (∏ i ∈ s, x i)]⟩
  have dg : ∀ μ ∈ f.support, ∀ i, μ i ≤ Y := fun μ m i =>
    (MvPolynomial.monomial_le_degreeOf i m).trans ((MvPolynomial.degreeOf_le_totalDegree f i).trans p1)
  have cd : f.support.card ≤ (Y + 1) ^ Fintype.card κ := (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (Y + 1))
    (fun μ : κ →₀ ℕ => ⇑μ) (fun μ m => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (dg μ m i)))
    DFunLike.coe_injective.injOn).trans_eq (by simp)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (w942729 _ (2 * 2 ^ Y * H + Fintype.card κ * (Y * H)) _ fun μ m => (logHeight₁_mul_le _ _).trans (add_le_add ?_
    (w942729 _ _ _ fun i _ => ?_).2)).1.trans ?_
  · have a := (w942729 (fun _ => 1) H (Finset.range (f.coeff μ).natAbs) fun _ _ => by simpa using H0).1
    have b : ((f.coeff μ).natAbs : ℝ) ≤ 2 ^ Y := by rw [Nat.cast_natAbs, Int.cast_abs]; exact p2 μ
    rw [Finset.sum_const, Finset.card_range, nsmul_one] at a
    have c : logHeight₁ (algebraMap ℤ k (f.coeff μ)) = logHeight₁ ((f.coeff μ).natAbs : k) := by
      rcases Int.natAbs_eq (f.coeff μ) with e | e <;> conv_lhs => rw [e]
      · rw [map_natCast]
      · rw [map_neg, map_natCast, logHeight₁_neg]
    nlinarith
  · rw [logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (dg μ m i)) (h i) (by rw [logHeight₁_eq_logHeight]; exact logHeight_nonneg _) Y.cast_nonneg
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cd) (by positivity)).trans_eq ?_
    push_cast
    ring
theorem w220678 {κ : Type} [Fintype κ] {Y : ℕ} {q : Polynomial (MvPolynomial κ ℤ)} (hs : w153745 q Y) :
    ∃ g ≤ (2 * Y + 1) * ((Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) + 1), ∀ (k : w870640) [NumberField k] (u : κ → k) (b : k)
    (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) → q.eval₂ (w059768 u) b = 0 → logHeight₁ b ≤ g * H := by
  have hq := hs.1
  have hg := fun i => w997253 (hs.2.2 i)
  generalize (Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) = G at hg ⊢
  have hG : ∀ i < q.natDegree, G ≤ G := fun _ _ => le_rfl
  refine ⟨(2 * q.natDegree + 1) * (G + 1), Nat.mul_le_mul_right _ (by have := hs.2.1; omega), fun k _ u b H d h e => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at e
  generalize q.natDegree = n at hG e ⊢
  rcases n with _ | n
  · simp at e
  have H0 := (v778051.trans_le d).le
  have w400965 := mul_nonneg G.cast_nonneg H0
  have := w758821 (H := (G + 1) * H) (by linarith) b n (fun i => w059768 u (q.coeff i)) fun i a => (hg i k u H d h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hG i (Nat.lt_succ_of_le a)).trans (Nat.le_succ G)) H0)
  rw [eq_neg_of_add_eq_zero_left e, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this ⊢
  linarith
section
variable (loc : w175273.R.w894079) (wt : w228282.w642562.w930260) (z : w182391 C ζ) (G : w141995 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (w314287 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ w455416 G.x) (w582664 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ p₀))
  (E : w611616 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m) {X : ℕ} (hX : w299695.w524132 X)
  (sz : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card < X) (fr : w651823 C ζ m₀ X)
include loc wt z w314287 e0 hΨ w582664 x0 n₀ hj E hX sz fr
theorem w245623 {c : ℕ} (w382967 : c = w299695.E 9 X) (t : Fin G.n → G.K) (w942729 : ∀ ψ ∈ Ψ, w943200 t (N * ψ) X) :
    ∀ a, w145762 Ψ N e a t → ∀ y (k₀ k : w870640) [NumberField k₀] [NumberField k] (η : ℝ) (s : v921748)
    (pt : w377109 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → k₀ ≤ k → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : w870640) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1))) → finrank ℚ k * A ≤ d * finrank ℚ k₀ → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * g) + d + (C.r 3 + 1) * A + A' + c ≤ B → (∃ O, s O) →
    (∀ p, s p → w565278 (C.𝒯 3) (v343061 (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → v426013 k₀ (w056596 C ζ m₀ m c B η k₀ y) 1 (d * (g * (η + 1)) / A' + 0) s := by
  intro a tow y k₀ k _ _ η s pt g d A A' B hy w512593 l₀ n0 hp h0 hb hd w160042 hc ⟨p₁, h₁⟩ hQ
  have hL := loc D C ζ z m₀ G.n N e G.M X G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 w314287 e0 G.pos n₀
    (tow.1.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) (fun o => ⟨w582664 o, by rw [map_mul, map_natCast, hj]⟩)
    hX sz fr w942729
  rw [← w382967] at hL
  clear w382967 sz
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
theorem w926146 (w959335 : w399838.w293061.w839511) (al : w399838.w123946 X ζ) (w125775 : m ≤ X) (w631462 : ∀ ψ ∈ insert 0 Ψ, w943200 G.ξ ψ X)
    (tow : ∀ a, ∃ t : Fin G.n → G.K, w145762 Ψ N e a t ∧ ∀ ψ ∈ Ψ, w943200 t (N * ψ) X) : ∃ c ≤ w299695.E 12 X,
    ∀ y (k : w870640) [NumberField k] η (P : ℕ) (s : v921748) (pt : w377109 G.x →+* ℂ),
    C.w231743 k y → 0 ≤ η → (∀ c, w448691 η (v343061 (C.θ 3) c₀ y c)) → 2 ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ O, s O → (∀ c, v343061 (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) < 1) →
    v426013 k (w056596 C ζ m₀ m c (P ^ c) η k y) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  obtain ⟨c₁, e₁⟩ : ∃ c₁, c₁ = w299695.E 9 X := ⟨_, rfl⟩
  have w005232 := w245623 loc wt z G w314287 e0 hΨ w582664 x0 n₀ hj E hX sz fr e₁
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
  obtain ⟨g₁, q₁, hg₁⟩ := w220678 hq
  obtain ⟨g, hg⟩ : ∃ g, g = g₁ * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a * Y ^ Fintype.card F := ⟨_, rfl⟩
  obtain ⟨c, w766565, hc⟩ : ∃ c, c + c₁ ≤ w299695.E 12 X ∧ ∀ P, 2 ≤ P → (fun A => m * ((C.r 3 + 1) * (A + 1) * g) + d * A +
      (C.r 3 + 1) * A + w129223 (A ^ Ψ.card) (d * A * g) P + (A ^ Ψ.card + (c₁ + (M * G.M + 1)))) (w129223 Ψ.card (d * g) P) ≤ P ^ c := by
    have w778853 : X ≤ c₁ := e₁ ▸ w633640 9 X
    have h₁ := hX.mono w778853
    replace a1 : a ≤ c₁ := a1.trans (e₁ ▸ w848451 (by omega) X)
    have w247127 : d ≤ w299695.E 1 c₁ := by rw [hd]; exact v357555 h₁
    have w187560 : g ≤ w299695.E 1 c₁ := by
      rw [Fintype.card_option, Fintype.card_fin] at q₁
      exact hg.trans_le ((Nat.add_le_add_right (Nat.mul_le_mul_right _ q₁) _).trans (v357555 h₁))
    have w850106 : c₁ + (M * G.M + 1) ≤ w299695.E 1 c₁ := v357555 h₁
    have hW := h₁.E 1
    have w392929 := (w633640 1 c₁).trans (w633640 1 _)
    have w705478 : w299695.E 1 (w299695.E 1 c₁) + c₁ ≤ w299695.E 12 X := le_trans (v357555 (hW.E 1)) (by rw [e₁, w579519, w579519, w579519])
    generalize w299695.E 1 c₁ = W at w247127 w187560 w850106 w705478 hW
    have w544015 := w069654 hW
    have pd := w399838.w293061.v921748.const (X := W) d
    have w605533 := fun {j j' n d} (n' : w399838.w293061.v921748 j W n) (d' : w399838.w293061.v921748 j' W d) => show w399838.w293061.v921748 _ W (fun P => w129223 (n P) (d P) P) from
      (((w399838.w293061.v921748.const 2).mul .v011996).mul (n'.mul d')).add (.const 1)
    have w191004 := w605533 (.const Ψ.card) (pd.mul (.const g))
    have pr := w399838.w293061.v921748.const (X := W) (C.r 3 + 1)
    exact ⟨_, w705478, ((((((w399838.w293061.v921748.const m).mul ((pr.mul (w191004.add (.const 1))).mul (.const g))).add (pd.mul w191004)).add
      (pr.mul w191004)).add (w605533 (w191004.pow Ψ.card) ((pd.mul w191004).mul (.const g)))).add ((w191004.pow Ψ.card).add
        (.const (c₁ + (M * G.M + 1))))).ex hW⟩
  refine ⟨c + c₁, w766565, fun y k _ η P s pt w660186 w512593 hs w260135 n0 hp h0 hQ => ?_⟩
  clear w766565 e₁ sz q₁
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
  · obtain ⟨t, w731930, w942729⟩ := tow (ex a)
    exact (w005232 t w942729 _ w731930 y k k₁ η _ pt g _ A A' B w660186.1 w512593 (l₀.trans l₁) n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb ((Nat.mul_le_mul_right A r₁).trans_eq (mul_right_comm _ _ _)) A1 (by omega) ne fun _ => id).mono (fun _ h => h.mono w512593 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end
theorem w509536 (wt : w228282.w642562.w930260) (hh : w228282.w642562.v019152) (w938749 : w399838.w293061.w250492) (mono : w399838.w293061.w314115) (w959335 : w399838.w293061.w839511) (free : w399838.w293061.w021657)
    (loc : w175273.R.w894079) : w837530.R.w422527 false := by
  intro D C ζ z m₀ R w684624 w566685
  have w986238 := w399838.w293061.w986238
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
      ((w399838.w293061.v921748.const (X := c) (C.r 3 + 1)).mul (((w399838.w293061.v921748.const (C.r 3 + 1)).mul .v011996).pow c)).ex (hm.mono w871141)⟩
  refine ⟨m, d + c, by omega, w685942, fun y y' k _ ξ P w322294 _ w260135 => ?_⟩
  have w660186 := w322294.1
  have hs := fun c₀ c => w761352 hh w322294 c₀ c (.refl ℂ)
  replace hd := (hd P w260135).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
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
  · obtain ⟨G, pt, X, w253382, w933439, nR, q⟩ := w938749 _ (fun o : Option _ => o.elim ζ (v343061 (C.θ 3) c₀ y)) (20 * R₁ + 20) R₁ h₁
      (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨p₀, x0, n₀, hj⟩ := w399838.w293061.w603415 w684624 (w588463.trans w253382) q Function.injective_id w660186.1 n0 fun _ => rfl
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
    obtain ⟨c', l, hcc⟩ := w926146 (m := m) loc wt z G w314287 e0 ((Finset.forall_mem_insert _ _ _).2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2.v703851⟩)
      (fun o => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2
        ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩))) x0 n₀ hj (Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset, Fintype.card_coe]
          omega)).some hm s1 (fr.mono (w513344.trans w910918)) w959335 (w399838.w293061.w758391 w684624.2.2.1 (by omega)) le_rfl
      ((Finset.forall_mem_insert _ _ _).2 ⟨w574175 hm, fun ψ h => em ▸ ((hΨ ψ h).2.mono l1).v159054 hY (by rw [Fintype.card_fin]; omega)
        fun i => (q.w455305 i).mono w702372⟩) fun a => (tow a).imp fun t h => ⟨h.1, fun ψ u => (h.2 ψ u).mono (l1.trans w910918)⟩
    rw [← w382967] at l
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc y k η _ _ pt w660186 w512593 (hs c₀) (w260135.trans PP) n0 q.ev
      (fun ψ h u => (hΨ ψ h).1 (q.w938749 ψ (hΨ ψ h).2 u)) fun p b => b.2).mono (fun _ h => h.mono w512593 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg w512593 P0.le]
end w581521.H.U.w310518
