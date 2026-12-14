import P.M66044

set_option autoImplicit false
noncomputable section
namespace w056784.w023567
open w810138 w228282 w810138.w250134
open w299695 (w524132 w731930 E Le)
open w228282.w642562 (w870640 ht w909225 w654877)
open w228282.w642562.w231710

section
variable {γ γ' ν Φ F : Type} [Fintype γ] [Fintype γ'] [Fintype ν] [Fintype Φ] [Field F] {X Y Y' : ℕ} {κ : γ → F} {x : ν → F}
theorem w680139 {κ' : γ' → F} (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') : w978905 Y' κ' x ≤ w978905 Y κ x :=
  fun _ h => w071595 h l hκ id
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem w072722 (κ : γ → F) (η : γ' → F) : Set.range κ ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inl i, e⟩
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem v153280 (κ : γ → F) (η : γ' → F) : Set.range η ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inr i, e⟩
theorem w465854 [CharZero F] {y : Φ → F} (h : v568754 X Y (Sum.elim κ (Sum.elim x y)))
    (inj : ∀ φ, Sum.elim (0 : ν → F) φ ∈ w978905 (w731930 4 X) κ (Sum.elim x y) → φ = 0) :
    Module.finrank F (w978905 (w731930 4 X) κ (Sum.elim x y)) = Module.finrank F (w978905 (w731930 4 X) κ x) := by
  have r : ∀ v ∈ w978905 (w731930 4 X) κ (Sum.elim x y), v ∘ .inl ∈ w978905 (w731930 4 X) κ x := fun v h => by
    have := w071595 h le_rfl subset_rfl Sum.inl
    rwa [Sum.elim_comp_inl] at this
  let f : w978905 (w731930 4 X) κ (Sum.elim x y) →ₗ[F] w978905 (w731930 4 X) κ x :=
    ⟨⟨fun v => ⟨v.1 ∘ .inl, r _ v.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => ?_, fun w => ?_⟩).finrank_eq
  · have e' : v.1 = Sum.elim (0 : ν → F) (v.1 ∘ .inr) := funext (Sum.rec (congrFun (congrArg Subtype.val e)) fun _ => rfl)
    exact Subtype.ext (e'.trans (by rw [inj (v.1 ∘ .inr) (by rw [← e']; exact v.2)]; exact Sum.elim_zero_zero))
  · obtain ⟨φ, a⟩ := h.w870749 w.2
    exact ⟨⟨_, w680139 h.le subset_rfl a⟩, rfl⟩
end

theorem w228978 {X K j K' : ℕ} {h S B : ℝ} (hX : w524132 X) (a : h ≤ w731930 K (w731930 j X) * S) (b : S ≤ w731930 3 X * B) (w858269 : 0 ≤ B)
    (l : K + j + 4 ≤ K') : h ≤ w731930 K' X * B := by
  have : w731930 K (w731930 j X) * w731930 3 X ≤ w731930 K' X := ((Le.mul (j := K + j + 3) (fun _ => (w299695.w506559 _ _ _).trans_le
    (w299695.w249048 (by omega) X)) fun _ => w299695.w249048 (by omega) X) hX).trans (w299695.w249048 l X)
  refine (a.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) w858269

theorem w609443 {g r M n : ℕ} {k : w870640} {X α : Type} [Fintype X] {D : w632472 g r M k X α} {W : Submodule k (D.w648101 → k)}
    {d : Fin n → D.w648101 → k} (hn : n = Module.finrank k W) (hd : ∀ i, d i ∈ W) (b : D.w328365 d) {u} (hu : u ∈ W)
    (h0 : ∀ p, u (D.c₀, .inl p) = 0) : u = 0 := by
  obtain ⟨I, hI⟩ := b
  let f : W →ₗ[k] Fin n → k := ⟨⟨fun v j => D.w131897 v (I j), fun _ _ => funext fun j => by
    simp [w632472.w131897, mul_add, Finset.sum_add_distrib]⟩, fun _ _ => funext fun j => by
      simp [w632472.w131897, Finset.mul_sum, mul_left_comm]⟩
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) (by rw [← hn, Module.finrank_fin_fun])).2
    fun w => ⟨∑ i, w i • ⟨d i, hd i⟩, funext fun j => by
      have : ∀ i, f ⟨d i, hd i⟩ j = (1 : Matrix _ _ k) j i := congrFun (congrFun hI j)
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, this]
      simp [Matrix.one_apply]⟩
  exact congrArg Subtype.val ((injective_iff_map_eq_zero f).1 this ⟨u, hu⟩ (funext fun j => by simp [f, w632472.w131897, h0]))

attribute [local irreducible] w299695.E w299695.w731930 in
theorem v537254 (w814766 : H.w776904 (w731930 20)) (t0 : w719686) (w399631 : w344126) (t2 : w104943) (en : w793860) (w537118 : w920300) (w582664 : w296086) : w811879 := by
  intro g r M k _ X α _ _ _ _ D N _ ok _ t hW
  obtain ⟨p1, p2, -⟩ := w708056 k hW
  have w042049 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have hN := ok.w641148
  have c0 := ok.card
  have c1 : Fintype.card D.Φ ≤ Fintype.card D.w648101 :=
    Fintype.card_le_of_injective (Prod.map id .inr) (Function.injective_id.prodMap Sum.inr_injective)
  have c2 : Fintype.card (w247873 g r M) + Fintype.card X ≤ Fintype.card D.w648101 :=
    Fintype.card_sum.ge.trans (Fintype.card_le_of_injective _ (Prod.mk_right_injective D.c₀))
  have w915672 : Fintype.card (α ⊕ Option (Fin 4 × w529675 g M)) ≤ Fintype.card (α ⊕ w550987 g r M X) := Fintype.card_le_of_injective
    (Sum.map id fun j => .inl (none, true, j)) (Function.injective_id.sumMap fun _ _ e => by simpa using e)
  obtain ⟨n, hn⟩ : ∃ n, n = w731930 9 N := ⟨_, rfl⟩
  have w856897 : N ≤ n := hn ▸ w299695.w765902 9 N
  have w779923 : ∀ {X : ℕ} {a b B : ℝ}, n ≤ X → a + (w909225 k + t + Module.finrank ℚ k) ≤ B → 0 ≤ B → b ≤ w731930 9 N * B →
      a + b + (w909225 k + t + Module.finrank ℚ k) ≤ w731930 3 X * B := fun {X a b B} l h1 h2 h3 => by
    have : ((1 + n : ℕ) : ℝ) ≤ w731930 3 X := Nat.cast_le.2 ((show Le 3 X (1 + n) by with_reducible_and_instances repeat' first | exact .v570375 le_rfl | exact .v570375 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .v458496 (by omega)) ((hN.mono w856897).mono l))
    rw [← hn] at h3
    push_cast at this
    nlinarith
  have key : ∀ ρ (γ : Type) [Fintype γ] (κ : γ → k) P, Set.range D.v760515 ⊆ Set.range κ → Fintype.card γ + ρ * (2 * N) ≤ n →
      n ≤ P → Module.finrank k (w978905 P κ D.x) < ρ →
      ht D.x ≤ w731930 (w731930 (99 * ρ) n) P * (ht κ + (w909225 k + t + Module.finrank ℚ k)) := by
    intro ρ
    induction ρ with
    | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ ρ ih =>
    intro γ _ κ P hκ w289069 w716020 rk
    rw [Nat.succ_mul] at w289069
    have w173738 := w299695.w765902 (99 * ρ) n
    rw [mul_add 99, mul_one, add_comm _ 99, ← w299695.w506559]
    generalize w731930 (99 * ρ) n = a at ih w173738 ⊢
    generalize ρ * (2 * N) = m at ih w289069
    have fin : ∀ (γ : Type) [Fintype γ] (κ : γ → k) P (W : Submodule k _) δ Δ φ₀, Set.range D.v760515 ⊆ Set.range κ →
        Set.range (D.w131897 δ) ∪ Set.range (D.v413562 δ φ₀ D.c₀) ⊆ Set.range κ → Fintype.card γ + m + N ≤ n → n ≤ P →
        Module.finrank k W < ρ + 1 → w978905 P κ D.x ≤ W → δ ∈ W → δ ≠ 0 → D.w599387 δ Δ →
        (∀ φ, Sum.elim δ φ ∈ w978905 P κ (Sum.elim D.x (D.w511031 δ)) → φ = φ₀) →
        ht D.x ≤ w731930 (a + 4 + 44 * 2 ^ n) P * (ht κ + (w909225 k + t + Module.finrank ℚ k)) := by
      intro γ _ κ P W δ Δ φ₀ h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 un
      have cc : Fintype.card (γ ⊕ D.w648101 ⊕ D.Φ) ≤ n := by rw [Fintype.card_sum, Fintype.card_sum]; omega
      obtain ⟨X, x1, w838305, s⟩ := v512875 (Sum.elim κ (Sum.elim D.x (D.w511031 δ))) 0 ((hN.mono w856897).mono h4) (cc.trans h4)
      have l := x1.trans (w299695.w765902 4 X)
      rcases ((w680139 l subset_rfl).trans w911673).eq_or_lt with e | e
      · obtain ⟨φ, b⟩ := s.w870749 (e.ge h7)
        obtain rfl := un φ (w680139 l subset_rfl b)
        exact absurd (en _ _ _ k _ _ _ D N κ ok h1 X _ δ Δ φ (hn ▸ h4.trans x1) s w004267 h2 b) w376869
      · have := Submodule.finrank_lt_finrank_of_lt e
        refine (ih γ κ _ h1 (by omega) (h4.trans l) (by omega)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
          (by linarith [w846707 κ]))
        rw [w299695.w506559, ← w299695.w506559 (a + 4)]
        exact w299695.w566885 _ (w838305.trans (w299695.w249048 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos cc)) P))
    obtain ⟨b, hb⟩ : ∃ b, b = (a + 4 + 44 * 2 ^ n + 8 + 99) * (2 ^ n + 1) := ⟨_, rfl⟩
    have w085426 : a + 4 + 44 * 2 ^ n + 8 + 99 ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have w905775 : Fintype.card (γ ⊕ D.w648101) ≤ n := by rw [Fintype.card_sum]; omega
    refine (w562050 w814766 hW (κ := κ) (x := D.x) id (K := b + 17) ((hN.mono w856897).mono w716020) w905775 w716020
      (fun v _ e => by simpa using e) fun X Y B x1 s fr hB => ?_).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (w299695.w249048 ((show Le 99 a _ by rw [hb]; with_reducible_and_instances repeat' first | exact .v570375 le_rfl | exact .v570375 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .v458496 (by omega)) ((hN.mono w856897).mono w173738)) P)) (by linarith [w846707 κ]))
    have w974855 := w716020.trans x1
    have l := w299695.w765902 4 X
    have w971503 : ht κ + 1 ≤ B := by linarith
    have w858269 : 0 ≤ B := by linarith [w846707 κ]
    replace rk := (Submodule.finrank_mono (w680139 (x := D.x) (x1.trans l) (subset_refl (Set.range κ)))).trans_lt rk
    have w482155 := t0 _ _ _ k _ _ _ D N κ ok hκ X Y (w856897.trans w974855) s
    by_cases z : w978905 (w731930 4 X) κ D.x = ⊥
    · refine ((w449148 (Sum.elim κ D.x) Sum.inr_injective).trans (s.ht .inl fun v w573381 e => ?_)).trans (mul_le_mul
        (Nat.cast_le.2 (w299695.w249048 (by omega) X)) w971503 (by linarith [w846707 (Sum.elim κ D.x ∘ .inl)]) (Nat.cast_nonneg _))
      have e' : v = Sum.elim (0 : γ → k) (v ∘ .inr) := funext (Sum.rec (congrFun e) fun _ => rfl)
      rw [e', show v ∘ .inr = 0 from z.le (w920107.2 (by rw [← e']; exact w829952 s.le w573381))]
      exact Sum.elim_zero_zero
    rcases w537118 _ _ _ k _ _ _ D N κ ok hκ _ B z w482155 fr w971503 with ⟨δ, d1, d2, d3, w485701, w531433⟩ | ⟨q, d, d1, d2, d3, w485701⟩
    · obtain ⟨Δ, hΔ⟩ := w482155 δ d1
      have z0 : (0 : k) ∈ Set.range (Sum.elim κ (D.w511031 δ)) := w072722 _ _ (hκ ⟨.inr (some (2, D.c₀.1 none)), rfl⟩)
      refine w228978 s.w641148 (fin _ (Sum.elim κ (D.w511031 δ)) _ _ δ Δ 0 (hκ.trans (w072722 _ _)) (by
        rw [d3, w485701]; rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact z0) (by rw [Fintype.card_sum]; omega) (w974855.trans l) rk
        (w680139 le_rfl (w072722 _ _)) d1 d2 hΔ fun φ h => funext fun j => ?_) (by rw [w796040]; exact w779923 w974855 hB w858269 w531433) w858269 (by omega)
      have := h _ ((w802456 (.inr (.inr j)) (.inl (.inr j))).mono (le_trans (by norm_num) (s.w641148.w731930 4))) (by simp)
      rw [w434880, w724294, w724294] at this
      exact (sub_zero _).symm.trans this
    choose Δ hΔ using fun i => w482155 _ (d2 i)
    have w475049 := hκ.trans (w072722 κ (D.w131897 (d 0)))
    have inj : ∀ φ, Sum.elim (0 : D.w648101 → k) φ ∈ w978905 (w731930 9 (w731930 4 X)) (Sum.elim κ (D.w131897 (d 0))) (Sum.elim D.x (D.w511031 (d 0))) →
        φ = 0 := fun φ h => funext fun j => (mul_eq_zero.1 (congrFun (w609443 d1 d2 d3 (w399631 _ _ _ k _ _ _ D N κ ok hκ _ _ _ _ _ φ
          ((w856897.trans w974855).trans l) (by omega) (d2 0) (hΔ 0) (Set.union_subset (w072722 _ _) (v153280 _ _)) h) fun _ => rfl)
          (j.1, .inr j.2))).resolve_left fun e => Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (j.1.2 o))
            ((ok.x j.1 (.inr j.2)).symm.trans (congrArg Subtype.val e))
    rw [w299695.w506559] at inj
    have w079641 := w974855.trans (w299695.w765902 (9 + 4) X)
    have cc : Fintype.card ((γ ⊕ w247873 g r M) ⊕ D.w648101 ⊕ D.Φ) ≤ n := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]; omega
    refine w228978 s.w641148 (w562050 w814766 hW (κ := Sum.elim κ (D.w131897 (d 0))) (x := Sum.elim D.x (D.w511031 (d 0))) .inl
      (K := a + 4 + 44 * 2 ^ n + 8) (s.w641148.w731930 (9 + 4)) cc w079641
      (fun v w573381 e => ?_) fun X' Y' B' w223984 s' fr' hB' => ?_)
      (by rw [w796040]; exact w779923 w974855 hB w858269 w485701) w858269 (by omega)
    · have e' : v = Sum.elim (0 : γ ⊕ w247873 g r M → k) (Sum.elim (0 : D.w648101 → k) (v ∘ .inr ∘ .inr)) :=
        funext (Sum.rec (fun i => congrFun e (.inl i)) (Sum.rec (fun i => congrFun e (.inr i)) fun _ => rfl))
      rw [e', inj (v ∘ .inr ∘ .inr) (w920107.2 (by rw [← e']; exact w573381)), Sum.elim_zero_zero, Sum.elim_zero_zero]
    have w166225 := w223984.trans (w299695.w765902 4 X')
    have le := w680139 (x := D.x) ((w299695.w249048 (by norm_num : 4 ≤ 9 + 4) X).trans w166225) (w072722 κ (D.w131897 (d 0)))
    have w572631 : 0 ≤ B' := by linarith [w846707 (Sum.elim κ (D.w131897 (d 0)))]
    rcases le.eq_or_lt with e | e
    · choose φ hφ using fun i => s'.w870749 (e.ge (d2 i))
      replace hφ := fun i => w680139 s'.le subset_rfl (hφ i)
      obtain ⟨S, -, hS⟩ := t2 _ _ _ k _ _ _ D N _ ok w475049 _ _ _ (hΔ 0) (v153280 _ _) (w680139 (hn ▸ w079641.trans w166225) subset_rfl (hφ 0))
      have hγ := w582664 _ _ _ k _ _ _ D N _ ok w475049 _ B' q d φ (by
        rw [w465854 s' fun φ h => inj φ (w680139 w166225 subset_rfl h), e, d1]) (fun i => ⟨hφ i, _, hΔ i⟩) d3 (v153280 _ _)
        (fun c => funext fun χ => Subtype.ext ((hS c χ).trans (hS _ χ).symm)) fr' (by linarith)
      refine w228978 s'.w641148 (fin _ (Sum.elim (Sum.elim κ (D.w131897 (d 0))) (D.v413562 (d 0) (φ 0) D.c₀)) _ _ _ _ (φ 0)
        (w475049.trans (w072722 _ _)) (Set.union_subset ((v153280 _ _).trans (w072722 _ _)) (v153280 _ _))
        (by rw [Fintype.card_sum, Fintype.card_sum]; omega) (w079641.trans w166225) rk ((w680139 le_rfl (w072722 _ _)).trans le) (d2 0)
        (fun e => by obtain ⟨I, hI⟩ := d3; simpa [e, w632472.w131897] using congrFun (congrFun hI 0) 0) (hΔ 0)
        fun ψ h => sub_eq_zero.1 (inj _ ?_)) (by rw [w796040]; exact w779923 (w079641.trans w223984) hB' w572631 hγ) w572631 le_rfl
      convert w680139 w166225 subset_rfl (sub_mem (w680139 le_rfl (w072722 _ _) h) (hφ 0)) using 1
      exact funext (Sum.rec (fun _ => (sub_self _).symm) fun _ => rfl)
    · have := Submodule.finrank_lt_finrank_of_lt e
      exact w228978 s'.w641148 (ih _ _ _ w475049 (by rw [Fintype.card_sum]; omega) (w079641.trans w166225) (by omega))
        (hB'.trans (le_mul_of_one_le_left w572631 (Nat.one_le_cast.2 (le_trans (by norm_num) (s'.w641148.w731930 3))))) w572631 (by omega)
  have b : 65536 ≤ N := hN
  have w747348 : Fintype.card (α ⊕ Option (Fin 4 × w529675 g M)) ≤ N := by omega
  have w583709 : Fintype.card D.w648101 + 1 ≤ N := by omega
  have w462446 : w731930 (99 * (Fintype.card D.w648101 + 1)) n ≤ E 2 N := by
    rw [hn, w299695.w506559]
    exact (w299695.w249048 (by omega) N).trans (w299695.v480059 hN (show Fintype.card D.w648101 + 2 ≤ N by omega))
  refine (key (Fintype.card D.w648101 + 1) _ D.v760515 n subset_rfl (((show Le 9 N _ from .add (.v570375 w747348) (.mul (.v570375 w583709)
    (.mul .v952775 (.v570375 le_rfl)))) hN).trans hn.ge) le_rfl (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq
    (Module.finrank_fintype_fun_eq_card k)))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by linarith [w846707 D.v760515]))
  exact ((w299695.w249048 w462446 n).trans (w299695.w566885 _ ((w299695.w765902 _ n).trans w462446))).trans_eq (w299695.w781078 2 N).symm

end w056784.w023567
