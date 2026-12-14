import P.M40368
import P.M69577
import P.M50720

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
open NumberField w581521.H.w933133 Height Module
attribute [local irreducible] w399838.A w299695.E
variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m m₀ c : ℕ}
theorem w936116 (w606828 : w334258) (fr : w399838.w293061.w651823 C ζ m₀ c) (z : w182391 C ζ) : ∀ (I : v167553 C m) x S X σ₁ u₁, w588642 I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → C.w180751 σ₁ (x false) (x true) u₁ → ∀ l Y (Λ : w046264 C ζ m₀ l Y), 0 < l → 2 ≤ Y →
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ v, w175273.w661643 C (x false) v → ∃ v', ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → w521768 O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      w902096 I Λ (w293067 l v) v' X x S O true := by
  intro I x S X σ₁ u₁ hat his t alg m1 l Y Λ w702372 w916073
  obtain ⟨M, M0, w064955, fr⟩ := fr l Y Λ w916073 _ (hat.2 true).1 _ (hat.2 true).2.1
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, M0, w064955, fun v w133764 => ⟨w293067 l (u₁ l) * w293067 l v * w293067 l (u' l), fun O σ w910977 hO w711549 e f g rel => ?_⟩⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨w747348, w583709, w462446⟩ := hat.2 true
  obtain ⟨u, mk⟩ := w606828 D C ζ z σ I.c₀ _ a1 _ w747348 a2 e fun c => by rw [← a3, ← w462446, f]
  obtain ⟨g', r, h⟩ := Λ.w670872 σ _ _ u e mk
  obtain ⟨T, q, A, -, w160042, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr O w910977 (fun c => w462446 c ▸ hO _) ⟨T, q, by
      simp only [← w462446]
      exact w810138.w954241.w780342 _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, w160042 t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := w689609 (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (w711549 _ (w363638 alg b) (w034976.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have w674330 := w200926 (i l w702372)
  have w399631 := w200926 (w133764 _ _ (C.mul _ _ _ _ _ _ _ mk m') l w702372)
  simp only [w305434] at w674330 w399631
  rw [r, mul_assoc, mul_assoc, ← w399631, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (w674330.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem w736484 (w606828 : w334258) (fr : w399838.w293061.w651823 C ζ m₀ c) (w513829 : w810138.w527224.w102575) (z : w182391 C ζ) (e : w611616 (C.r 3) Empty ↪ Fin m) {a : ℕ} (ho : w027524 a ζ) :
    ∀ y x' (k k' : w870640) [NumberField k'] (η : ℝ) c₀ T c₁ (s : v921748) (B : ℕ), C.w231743 k y → C.w231743 k x' → 0 ≤ η →
    (∀ c (σ : ℂ ≃+* ℂ), w448691 η (σ (v343061 (C.θ 3) c₀ y c))) → k ≤ k' → ζ ∈ k' → finrank ℚ k' ≤ B * finrank ℚ k → C.θ 3 y c₀ ≠ 0 →
    T ∈ C.𝒯 3 → m * ((C.r 3 + 6) * (a + 1)) ≤ B → (∃ O, s O) →
    (∀ O, s O → w413276 ζ (v343061 (C.θ 3) c₀ y) (v343061 (C.θ 3) c₀ x') T c₁ O) → w056596 C ζ m₀ m c B η k y s := by
  have w387164 := w936116 (m := m) w606828 fr z
  rintro y x' k k' _ η c₀ T c₁ s B w660186 w012825 w512593 hs le w973183 rk n0 hT hB ⟨O₁, hp₁⟩ hQ
  obtain ⟨τ, -, f1, f2, w207706, w816711, -⟩ := hQ O₁ hp₁
  obtain ⟨u₁, m1⟩ := w606828 D C ζ z τ c₀ y w660186.1 x' w012825.1 n0 f1 f2
  have w273140 : ∀ c, v343061 (C.θ 3) c₀ y c ∈ k' := fun c => le (w660186.2.2.2 c c₀)
  have w462553 : ∀ c, v343061 (C.θ 3) c₀ x' c ∈ k' := fun c => le (w012825.2.2.2 c c₀)
  obtain ⟨u, u1, w780697⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = v343061 (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = v343061 (C.θ 3) c₀ x' c := ⟨fun j c => cond j ⟨_, w462553 c⟩ ⟨_, w273140 c⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, w884323, w816662, w619415, w661104, -, -, w264725⟩ := v812463 e c₀ true (u false c₁ - u true c₁) ⟨ζ, w973183⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => w207706 (by rw [← w780697, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, v343061 (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ∀ σ : ℂ ≃+* ℂ, (∀ c, σ (v343061 (C.θ 3) c₀ y c) = v343061 (C.θ 3) c₀ x' c) →
      ((∏ c ∈ T, u true c : k') : ℂ) = σ (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) := fun σ h => by simp [w780697, h]
  have p0 : ∏ c ∈ T, v343061 (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at w816711
  have hat : w588642 (w290239 e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [w884323], Bool.forall_bool.2
    ⟨⟨w660186.1, n0, fun c => by simp only [w619415, u1]; rfl⟩, w012825.1, (w638885.w218289 z f1 m1 c₀).1.1 n0, fun c => by simp only [w619415, w780697]; rfl⟩⟩
  have his : ∀ X, Is (w290239 e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [w816662, w619415, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 ((p2 τ f2).symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, w619415, w619415]⟩, fun c => by rw [yz, w619415, w619415, w661104, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (finrank ℚ k')
  obtain ⟨H, w119855, w775326⟩ : ∃ H : ℝ, finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ finrank ℚ k' * (B * (η + 1)) :=
    ⟨finrank ℚ k' * ((a + 1) * (η + 1)), mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg a.cast_nonneg w512593]) d0, by
      have : ((m * ((C.r 3 + 6) * (a + 1)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 hB
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) d0)
      push_cast; ring⟩
  have d1 := mul_nonneg d0 w512593
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, logHeight₁ (u j c) ≤ H := Bool.forall_bool.2 ⟨fun c => (hs c (.refl ℂ) k' _ (u1 c)).trans (by linarith),
    fun c => (hs c τ k' _ ((w780697 c).trans (f2 c).symm)).trans (by linarith)⟩
  have hd : ∀ c, logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := w081924 (H := H) (by linarith) (u false c) (-u true c)
    rw [logHeight₁_neg, ← sub_eq_add_neg] at a
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose σ w711549 g1 g2 _ un mem w382937 using hQ
  have lt : ∀ (O : ValuationSubring ℂ) h, ∀ b ∈ k', b ∈ O → O.valuation (b - σ O h b) < 1 := fun O h b c d => by
    rw [Valuation.map_sub_swap]; exact w711549 O h b (w810138.w557246.w351632 _ c) d
  have w815567 : ∀ O, s O → ∀ c, O.valuation (v343061 (C.θ 3) c₀ y c - v343061 (C.θ 3) c₀ x' c) < 1 := fun O h c =>
    g2 O h c ▸ lt O h _ (w273140 c) (mem O h c)
  have w961203 : ∀ O, s O → ∀ i, (y' i : ℂ) ∈ O := fun O h => by
    have w293545 := fun c => (O.valuation_le_one_iff _).1 (w815567 O h c).le
    refine w264725 (fun x => (x : ℂ) ∈ O) (zero_mem _) (by simpa [u1, w780697] using w293545 c₁) (w810138.w557246.w566179 _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem O h c, fun c => by simpa [w780697] using sub_mem (mem O h c) (w293545 c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt O h _ (prod_mem fun c _ => w273140 c) (prod_mem (t := T) fun c _ => mem O h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un O h, inv_one]
      · rw [p2 _ (g2 O h), ← sub_sub_cancel (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) (σ O h _),
          Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un O h).symm), un O h, inv_one]
    · simpa [u1, w780697] using div_le_one_of_le₀ (w382937 O h c) zero_le
  refine ⟨w290239 e c₀ true, (cond · x' y), k', ‹_›, y', le, rfl, hat, by rwa [yz], rk, w161048 (w264725 (logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((w514559 _ (one_mem _) one_ne_zero (w065095.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [logHeight₁_inv]; linarith [w641163 (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, w910292 (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [logHeight₁_zero]; linarith) (·.elim)) w775326, fun P _ => ⟨his P, fun O h => ⟨w961203 O h,
      by simpa [yz, u1, w780697] using w815567 O h c₁⟩, fun l Y Λ lp _ w916073 => ?_⟩⟩
  obtain ⟨M, M0, w064955, hM⟩ := w387164 _ _ _ P τ u₁ hat (w761815 (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => w810138.w557246.w351632 _ (y' i).2) m1 l Y Λ lp.pos w916073
  refine ⟨M, M0, w064955.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)),
    fun v w133764 => (hM v w133764).imp fun v' hM O O' h _ n e' => ?_⟩
  obtain ⟨σ', w688585, hσ'⟩ := w513829 k' O O' (σ O h) e'.symm (w711549 O h)
  exact hM O' σ' (w427383 e' n) (fun i => (e'.ge (w961203 O h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) w688585
    ((hσ' _ w973183 ((g1 O h).symm ▸ w973183)).trans (g1 O h)) fun c => by
      simp only [w619415, u1, w780697, hσ' _ (w273140 c) ((g2 O h c).symm ▸ w462553 c), g2 O h c]
theorem w841306 (wt : w228282.w642562.w930260) (h0 : w228282.w642562.v019152) (zeta : w399838.w293061.w839511) (fr : w399838.w293061.w021657) (w606828 : w334258) (w513829 : w810138.w527224.w102575) : w837530.R.w422527 true := by
  intro D C ζ z m₀ R w684624 w277002
  have w986238 := w399838.w293061.w986238
  classical
  have w774495 : w299695.w524132 R := w684624.1
  have w059037 := w684624.2.1
  obtain ⟨a, w342685, a0, ho, fx, w397363⟩ := zeta ζ R w774495 z.1 w684624.2.2.1
  have cl := w736484 w606828 (fr D C ζ z m₀ R w684624 w277002) w513829 z (Fintype.equivFin _).toEmbedding ho
  have w693447 : Fintype.card (w611616 (C.r 3) Empty) ≤ w399838.A 3 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_bool, Fintype.card_empty]
    exact (w399838.w293061.v357555 w774495).trans (w986238 1 R w774495 (w399838.w293061.v357555 w774495))
  replace w342685 := w342685.trans (w986238 5 R w774495 (w399838.w293061.v357555 w774495))
  have u : ∀ {x}, x ≤ w299695.E 2 (w399838.A 3 R) → x ≤ w399838.A 9 R := fun h => h.trans
    ((w986238 2 _ (w399838.w693945.w641148 w774495) (w399838.w293061.v357555 (w399838.w693945.w641148 w774495))).trans (w399838.w693945.w400815.le.trans (w399838.w693945.w743159 (by decide))))
  replace w059037 := (le_self_add.trans w059037).trans (w399838.w293061.w214441 3 R)
  replace w774495 : w299695.w524132 (w399838.A 3 R) := w399838.w693945.w641148 w774495
  generalize w399838.A 3 R = c at cl w693447 w342685 u w059037 w774495
  generalize Fintype.card (w611616 (C.r 3) Empty) = m at cl w693447
  obtain ⟨d, w914363, hd⟩ := w299695.w086616.ex <| w299695.w086616.const (m * ((C.r 3 + 6) * (a + 1)) + C.r 3 * (2 ^ C.r 3 * C.r 3) + a)
  refine ⟨m, d + c, u (w299695.w718892 2 w693447), u (w299695.up (by rw [w914363]; exact w399838.w293061.v357555 w774495 : _ ≤ w299695.E 1 c)), fun y y' k _ ξ P pt w012825 w260135 => ?_⟩
  clear w914363 w693447 w342685 w059037 w277002 u
  obtain ⟨k₁, _, le, w973183, r⟩ := w397363 k
  replace hd := (hd P w260135).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have w512593 := w463965 ξ
  have key : v426013 k (w056596 C ζ m₀ m (d + c) B (ht ξ) k y) B (ht ξ / P + B) fun O => ¬ w839332 C y O ∧
      w228282.w642562.w337852 (w228282.w642562.w022064 (C.θ 3 y)) (w228282.w642562.w022064 (C.θ 3 y')) O ∧ y' ∉ w059429 (D.w499190 3) {y} := by
    refine (v426013.v458903 (W := w056596 C ζ m₀ m c B (ht ξ) k y) wt (w613431 wt a0) (v426013.v005054 wt
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × Fin (C.r 3)) (fun i O => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        w413276 ζ (v343061 (C.θ 3) i.1 y) (v343061 (C.θ 3) i.1 y') i.2.1 i.2.2 O) le_rfl (fun O _ b => ?_) fun i ⟨O, b⟩ => .v122109 wt
      (cl y y' k k₁ _ _ _ _ _ B pt.1 w012825 w512593 (w761352 h0 pt _) le w973183 (r.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)))
        b.1 b.2.1 (by omega) ⟨O, b⟩ fun O b => b.2.2))).mono (fun s h => h.mono w512593 le_rfl (Nat.le_add_left _ _)) ?_ ?_
    · obtain ⟨⟨w757149, ⟨σ, w711549, mv⟩, no⟩, va⟩ := b
      obtain ⟨c₀, n0, mem⟩ := w667821 C pt.1.1 O
      obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) = 1 := by
        by_contra! q
        exact w757149 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩
      have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
      obtain ⟨c₁, w382937⟩ := Finite.exists_max fun c => O.valuation (v343061 (C.θ 3) c₀ y c - v343061 (C.θ 3) c₀ y' c)
      refine ⟨(c₀, T, c₁), n0, hT, σ, w711549, fx O σ (v791575 va) w711549, fun c => (congrFun mv (c, c₀)).symm, fun e => no ?_, un, mem, w382937⟩
      have q : ∀ c, C.θ 3 y c / C.θ 3 y c₀ = C.θ 3 y' c / C.θ 3 y' c₀ := fun c => by
        have := w382937 c
        rwa [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      have n1 : C.θ 3 y' c₀ ≠ 0 := fun h => one_ne_zero ((div_self n0).symm.trans ((q c₀).trans (by rw [h, div_zero])))
      obtain ⟨γ, g, h⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y pt.1.1 y' w012825.1).1 ⟨C.θ 3 y' c₀ / C.θ 3 y c₀, div_ne_zero n1 n0,
        funext fun c => by rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, q c, div_mul_cancel₀ _ n1]⟩
      exact ⟨γ, g, y, rfl, h⟩
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, mul_one]
      omega
    · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
      have := div_nonneg w512593 P.cast_nonneg
      linarith
  obtain ⟨F, f1, f2, w207706⟩ := key
  exact ⟨F, f1, w322135 f2 (fun O b => ⟨⟨fun q => b.1.1 q rfl, b.2.1 rfl⟩, b.2.2⟩) le_rfl, w207706⟩
end w581521.H.U.w310518
