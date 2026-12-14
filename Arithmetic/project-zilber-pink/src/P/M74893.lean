import P.M50720
import P.M02019
import P.M13102

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.H.U
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval eval monomial)
open w810138.F (v343061)
open w810138.w527224 (w688599 w521768 v132842)
open scoped IntermediateField
open NumberField
attribute [local irreducible] w399838.A w299695.E
variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m m₀ c : ℕ}
theorem w936116 (w606828 : w334258) (fr : w399838.w293061.w651823 C ζ m₀ c) (z : w182391 C ζ) (w133764 : w170503 C) : ∀ (I : v167553 C m) x S X U N v σ₁ u₁, w588642 I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → w261936 D U (x false) → D.v547096 U N v → C.w180751 σ₁ (x false) (x true) u₁ →
    ∀ l Y (Λ : w046264 C ζ m₀ l Y), 0 < l → 2 ≤ Y → ∃ (M : ℕ) (v' : _), 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → w521768 O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      w902096 I Λ (w293067 l v) v' X x S O true := by
  intro I x S X U N v σ₁ u₁ hat his t alg w437290 hpr m1 l Y Λ w702372 w916073
  obtain ⟨M, M0, w064955, fr⟩ := fr l Y Λ w916073 _ (hat.2 true).1 _ (hat.2 true).2.1
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, w293067 l (u₁ l) * w293067 l v * w293067 l (u' l), M0, w064955, fun O σ w910977 hO w711549 e f g rel => ?_⟩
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
  have w399631 := w200926 (w133764 _ _ _ U N v (C.mul _ _ _ _ _ _ _ mk m') w437290 hpr l w702372)
  simp only [w305434] at w674330 w399631
  rw [r, mul_assoc, mul_assoc, ← w399631, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (w674330.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem w736484 (w606828 : w334258) (fr : w399838.w293061.w651823 C ζ m₀ c) (w513829 : w810138.w527224.w102575) (hH : w810138.w527224.w064731) (z : w182391 C ζ) (w133764 : w170503 C) (e : w611616 (C.r 3) Empty ↪ Fin m)
    {a : ℕ} (ho : w027524 a ζ) : ∀ y (k k₁ : w870640) [NumberField k₁] η U N v c₀ T (φ : k₁ →+* ℂ) c₁ (s : Finset ℕ) (B : ℕ), C.w231743 k y →
    C.v489348 k y η → k ≤ k₁ → ζ ∈ k₁ → w261936 D U y → D.v547096 U N v → C.θ 3 y c₀ ≠ 0 → T ∈ C.𝒯 3 →
    (m * ((C.r 3 + 6) * (a + 1)) + 1) * Module.finrank ℚ k₁ ^ 2 ≤ B → s.Nonempty →
    (∀ p ∈ s, w413276 ζ (v343061 (C.θ 3) c₀ y) T φ c₁ p) → w056596 C ζ m₀ m c B η y v s := by
  have w387164 := w936116 (m := m) w606828 fr z w133764
  rintro y k k₁ _ η U N v c₀ T φ c₁ s B w660186 hs le w973183 w437290 hpr n0 hT hB ⟨p₁, hp₁⟩ hQ
  obtain ⟨-, O₁, τ, -, -, f1, f2, w207706, w816711, -⟩ := hQ p₁ hp₁
  obtain ⟨x', u₁, m1, -⟩ := (C.ex 3 τ three_pos dvd_rfl (w057925 z f1)).1 y w660186.1
  obtain ⟨n1, r1⟩ := w638885.w218289 z f1 m1 c₀
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := w746292 k₁ φ
  have w197437 : ∀ b ∈ k₁, b ∈ k' := fun b h => (congrArg (· ∈ k') (hι ⟨b, h⟩)).mp (ι ⟨b, h⟩).2
  have w934913 : ∀ b ∈ k₁, τ b ∈ k' := fun b h => (congrArg (· ∈ k') ((hι' ⟨b, h⟩).trans (f2 ⟨b, h⟩).symm)).mp (ι' ⟨b, h⟩).2
  have w273140 : ∀ c, v343061 (C.θ 3) c₀ y c ∈ k₁ := fun c => le (w660186.2.2.2 c c₀)
  obtain ⟨u, u1, w780697⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = v343061 (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = τ (v343061 (C.θ 3) c₀ y c) :=
    ⟨fun j c => cond j ⟨_, w934913 _ (w273140 c)⟩ ⟨_, w197437 _ (w273140 c)⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, w884323, w816662, w619415, w661104, -, -, w264725⟩ := v812463 e c₀ true (u false c₁ - u true c₁) ⟨ζ, w197437 _ w973183⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => w207706 (by rw [← w780697, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, v343061 (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ((∏ c ∈ T, u true c : k') : ℂ) = τ (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) := by simp [w780697]
  have p0 : ∏ c ∈ T, v343061 (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at w816711
  have hat : w588642 (w290239 e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [w884323], Bool.forall_bool.2
    ⟨⟨w660186.1, n0, fun c => by simp only [w619415, u1]; rfl⟩, (C.wf _ _ _ _ m1).2.1, n1.1 n0, fun c => by simp only [w619415, w780697, r1]; rfl⟩⟩
  have his : ∀ X, Is (w290239 e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [w816662, w619415, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 (p2.symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, w619415, w619415]⟩, fun c => by rw [yz, w619415, w619415, w661104, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have w512593 := hs.1
  obtain ⟨t, w420966, t0, t1, t2⟩ := v790030 hs n0
  obtain ⟨H, w119855, w775326⟩ : ∃ H : ℝ, Module.finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ B * (η + 1) :=
    ⟨Module.finrank ℚ k₁ ^ 2 * ((a + 1) * (η + 1)), mul_le_mul (by exact_mod_cast hk') (by nlinarith [mul_nonneg a.cast_nonneg w512593])
      (by positivity) (by positivity), by
      have : ((m * ((C.r 3 + 6) * (a + 1)) * Module.finrank ℚ k₁ ^ 2 : ℕ) : ℝ) ≤ B :=
        Nat.cast_le.2 ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hB)
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
      push_cast; ring⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')
  have d1 := mul_nonneg d0 w512593
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, Height.logHeight₁ (u j c) ≤ H := Bool.forall_bool.2
    ⟨fun c => (w514559 _ (w197437 _ (le w420966)) t0 t1 (u1 c ▸ t2 c)).trans (by linarith), fun c => (w514559 _ (w934913 _ (le w420966))
      ((map_ne_zero τ).2 t0) (t1.map τ) (by rw [w780697, ← map_mul]; exact (t2 c).map τ)).trans (by linarith)⟩
  have hd : ∀ c, Height.logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := Height.logHeight₁_sub_le (u false c) (u true c)
    rw [totalWeight_eq_finrank] at a
    have := mul_le_of_le_one_right d0 (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose! pp O σ vp w711549 g1 g2 _ un mem w382937 using hQ
  have w731638 : ∀ p ∈ s, ∀ b ∈ k₁, σ p b = τ b := fun p h b c => (g2 p h ⟨b, c⟩).trans (f2 ⟨b, c⟩).symm
  have lt : ∀ p ∈ s, ∀ b ∈ k₁, b ∈ O p → (O p).valuation (b - τ b) < 1 := fun p h b c d => by
    rw [Valuation.map_sub_swap, ← w731638 p h b c]; exact w711549 p h b (w810138.w557246.w351632 _ c) d
  have w961203 : ∀ p ∈ s, ∀ i, (y' i : ℂ) ∈ O p := fun p h => by
    have w293545 := fun c => ((O p).valuation_le_one_iff _).1 (lt p h _ (w273140 c) (mem p h c)).le
    refine w264725 (fun x => (x : ℂ) ∈ O p) (zero_mem _) (by simpa [u1, w780697] using w293545 c₁) (w810138.w557246.w566179 _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem p h c, fun c => by simpa [w780697] using sub_mem (mem p h c) (w293545 c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt p h _ (prod_mem fun c _ => w273140 c) (prod_mem (t := T) fun c _ => mem p h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un p h, inv_one]
      · rw [p2, ← sub_sub_cancel (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) (τ _), Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un p h).symm),
          un p h, inv_one]
    · simpa [u1, w780697, w731638 p h _ (w273140 _)] using div_le_one_of_le₀ (w382937 p h c) zero_le
  have wp := fun p h => (w559312 (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p h)
  refine ⟨w290239 e c₀ true, (cond · x' y), k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz],
    hk'.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB), (w083503 hH (w264725 (Height.logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [Height.logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((w514559 _ (one_mem _) one_ne_zero (w065095.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [Height.logHeight₁_inv]; linarith [w641163 (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, w910292 (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [Height.logHeight₁_zero]; linarith) (·.elim))).trans w775326, fun P _ => ⟨his P, fun p h => ⟨pp p h, wp p h, w961203 p h,
      (w559312 _ _ _).2 (by simpa [yz, u1, w780697] using lt p h _ (w273140 c₁) (mem p h c₁))⟩, fun l Y Λ lp _ w916073 => ?_⟩⟩
  obtain ⟨M, v', M0, w064955, hM⟩ := w387164 _ _ _ P U N v τ u₁ hat (w761815 (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => w810138.w557246.w351632 _ (y' i).2) w437290 hpr m1 l Y Λ lp.pos w916073
  refine ⟨M, v', M0, w064955.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)), fun p h n O' e' => ?_⟩
  replace e' : O'.comap (algebraMap k' ℂ) = (O p).comap (algebraMap k' ℂ) := e'
  obtain ⟨σ', w688585, hσ'⟩ := w513829 k' (O p) O' (σ p) e'.symm (w711549 p h)
  have w969539 : ∀ b ∈ k₁, σ' b = τ b := fun b c => (hσ' b (w197437 b c) (w731638 p h b c ▸ w934913 b c)).trans (w731638 p h b c)
  exact hM O' σ' (w867645 O' (by rw [← map_natCast (algebraMap k' ℂ), ← w559312, e']; exact wp p h) (pp p h) n)
    (fun i => (e'.ge (w961203 p h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) w688585 ((w969539 _ w973183).trans f1) fun c => by
      simp only [w619415, u1, w780697, w969539 _ (w273140 c)]
end w581521.H.U
namespace w581521.H.U
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval eval monomial)
open w810138.F (v343061)
open w810138.w527224 (w688599 w521768 v132842)
open scoped IntermediateField
open NumberField
attribute [local irreducible] w399838.A w299695.E
theorem w841306 : w399838.w293061.w052258 := by
  intro w986238 zeta fr w606828 w513829 hH D C ζ z m₀ R w684624 w277002 w133764
  classical
  have w774495 : w299695.w524132 R := w684624.1
  have w059037 := w684624.2.1
  obtain ⟨a, w342685, a0, ho, fx, w397363⟩ := zeta ζ R w774495 z.1 w684624.2.2.1
  have cl := w736484 w606828 (fr D C ζ z m₀ R w684624 w277002) w513829 hH z w133764 (Fintype.equivFin _).toEmbedding ho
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
  have pa := w299695.w086616.v011996.mul (.const a)
  obtain ⟨d, w914363, hd⟩ := w299695.w086616.ex <| (((w299695.w086616.const (m * ((C.r 3 + 6) * (a + 1)) + 1)).mul (pa.pow 2)).add
    ((w299695.w086616.const (C.r 3)).mul ((w299695.w086616.const (2 ^ C.r 3)).mul (pa.mul (.const (C.r 3)))))).add (.const a)
  replace w914363 : d + c ≤ m * ((C.r 3 + 6) * (a + 1)) + 3 * a + 2 * C.r 3 + 2 ^ C.r 3 + 9 + c := by
    generalize m * ((C.r 3 + 6) * (a + 1)) = u1 at w914363 ⊢
    generalize 2 ^ C.r 3 = w780697 at w914363 ⊢
    omega
  refine ⟨m, d + c, u (w299695.w718892 2 w693447), u (w299695.up (w914363.trans (w399838.w293061.v357555 w774495))), fun y k η U N P v 𝒬 w660186 hs w437290 hpr w260135 hk hQ => ?_⟩
  clear w914363 w693447 w342685 w059037 w277002 u
  have := w660186.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  obtain ⟨k₁, _, le, w973183, r⟩ := w397363 k
  replace r := r.trans (Nat.mul_le_mul_right a hk)
  replace hd := (hd P w260135).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  refine (v426013.v458903 (W := w056596 C ζ m₀ m c B η y v) (· ∣ a) a.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) le_rfl)
    (fun s h => w262382 a0 s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s _ h => v426013.w240502
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × (k₁ →+* ℂ) × Fin (C.r 3)) (fun i p => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        w413276 ζ (v343061 (C.θ 3) i.1 y) i.2.1 i.2.2.1 i.2.2.2 p) le_rfl (fun p b => ?_) fun i t ⟨p, b⟩ g => .v122109
      (cl y k k₁ η U N v _ _ _ _ t B w660186 hs le w973183 w437290 hpr (g p b).1 (g p b).2.1 ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left r 2)).trans (by omega)) ⟨p, b⟩ fun p b => (g p b).2.2)).mono
    (W' := w056596 C ζ m₀ m (d + c) B η y v) (fun s h => h.mono hs.1 le_rfl (Nat.le_add_left _ _)) ?_ ?_
  · obtain ⟨pp, O, vp, w757149, g⟩ := hQ p (h p b).1
    obtain ⟨σ, w711549, x, w890725, mv, gen⟩ := g rfl
    obtain ⟨c₀, n0, mem⟩ := w667821 C w660186.1 O
    have f := fx O σ (w867645 O vp pp (h p b).2) w711549
    obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) = 1 := by
      by_contra! q
      exact w757149.1 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩ rfl
    have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
    obtain ⟨c₁, w382937⟩ := Finite.exists_max fun c => O.valuation (v343061 (C.θ 3) c₀ y c - σ (v343061 (C.θ 3) c₀ y c))
    refine ⟨(c₀, T, (σ : ℂ →+* ℂ).comp (algebraMap k₁ ℂ), c₁), n0, hT, pp, O, σ, vp, w711549, f, fun _ => rfl, fun e => mv ?_, un, mem, w382937⟩
    have q : ∀ c, σ (v343061 (C.θ 3) c₀ y c) = v343061 (C.θ 3) c₀ y c := fun c => by
      have := w382937 c
      rw [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    let F : w870640 := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q
    refine (gen.2 (k ⊓ F) ⟨w660186.1, FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : k ⊓ F ≤ k)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : k ⊓ F ≤ k)), ⟨w660186.2.2.1, w057925 z f⟩, fun i j => ⟨w660186.2.2.2 i j, ?_⟩⟩ w890725).2
    rw [← div_div_div_cancel_right₀ n0]
    exact F.div_mem (q i) (q j)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, NumberField.Embeddings.card, mul_one]
    exact le_trans (by gcongr) (le_trans (by omega) hd : C.r 3 * (2 ^ C.r 3 * (P * a * C.r 3)) ≤ B)
  · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have := div_nonneg hs.1 P.cast_nonneg
    linarith
end w581521.H.U
