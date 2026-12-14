import P.M36061
import P.M49751
import P.M60207
import P.M56094
import P.M10471
import P.M12340
import P.M93176
import P.M62958
set_option autoImplicit false
noncomputable section
section
set_option linter.deprecated false
namespace w228282.w556393
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem w653873 : w580425.w453536 := by
  intro κ _ R₀ hR hκ
  classical
  obtain ⟨e, w316332, he⟩ := ((w661183.w091031 κ).add (w661183.w091031 (Option κ))).v651521 (w299695.v791119 (k := 0) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  refine ⟨e, w316332, fun ι N A b h => ?_⟩
  have h0 : (w091031 κ N : ℤ) + w091031 (Option κ) N ≤ (N + 2) ^ e := by exact_mod_cast he N
  refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := w333840 A N fun i => (h i).2
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h4 ℚ x hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨P k, fun j => (h2 k j).trans (by linarith), fun i => h3 i k, rfl⟩)
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := w333840 (fun i (k : Option κ) => k.elim (-b i) (A i)) N (by
      rintro i (_ | k)
      exacts [(abs_neg _).trans_le (h i).1, (h i).2 k])
    obtain ⟨k, hk⟩ : ∃ k, P k none ≠ 0 := by
      by_contra hn
      have := congrFun (h4 ℝ (fun k => k.elim 1 x) fun i => by simp [v722287, dotProduct, hx]) none
      simp [v722287, fun k => not_not.1 (not_exists.1 hn k), h1] at this
    refine ⟨(P k none).natAbs, fun j => (P k none).sign * P k (some j), Int.natAbs_pos.2 hk, ?_, fun j => ?_, fun i => ?_⟩
    · have : (((P k none).natAbs : ℕ) : ℤ) ≤ (N + 2) ^ e := by
        rw [Int.natCast_natAbs]
        exact (h2 k none).trans (by linarith)
      exact_mod_cast this
    · rw [abs_mul, Int.abs_sign_of_ne_zero hk, one_mul]
      exact (h2 k _).trans (by linarith)
    · have := h3 i k
      simp only [dotProduct, Fintype.sum_option, Option.elim] at this
      simp only [mul_left_comm _ (P k none).sign, ← Finset.mul_sum]
      rw [← Int.sign_mul_self_eq_natAbs, eq_neg_of_add_eq_zero_right this]
      ring
end w228282.w556393
end
section
set_option linter.deprecated false
namespace w228282.w580425
open Matrix Complex w810138
open w228282.w205746 (w236842 Ext)
open w228282.w556393 (w378386 w973183 w406599 w091031 v722287 w273579 w341306)
variable {g r : ℕ}
theorem w482778 {c e : ℕ} {f : ℕ → ℕ} (h : w661183 e f) (k : c + 2 ≤ e) (n : ℕ) : w661183 (3 ^ n * e) fun N => (F c)^[n] (f N) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have := Nat.le_mul_of_pos_left e (show 0 < 3 ^ n by positivity)
    exact ((w661183.const (c + 2)).mul (ih.mul ih)).mono (by rw [pow_succ', mul_assoc]; omega)
theorem w909387 : w893247 := fun g R₀ hR hg => by
  have c1 : Fintype.card (w613553 g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, w661183 ((3 ^ 9) ^ S.card * (g + g + 2)) f ∧ ∀ (X : ℕ) (ε : v460876 g ℚ), w943200 X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, w943200 (f X) α ∧ w943200 (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * v133105 ℚ (fun _ : Fin 1 => j) = t • v133105 ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, w661183.v011996.mono (by simp), fun X ε a b c => ⟨1, one_mem _, ε, w661098 (w556393.w855779.mono a.v585129) a.v585129, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by
        rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
        exact w482778 hf (Nat.le_mul_of_pos_left _ (by positivity)) 9, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, w911673, h7⟩ := ih X ε a b c
      obtain ⟨β, β', w456038, w475049, w303567, w824431, ⟨t, w450000, w353047⟩, w629055⟩ : ∃ β β' : v460876 g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ w943200 ((F (g + g))^[7] (f X)) β ∧ w943200 ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * v133105 ℚ (fun _ : Fin 1 => i) = t • v133105 ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * v133105 ℚ (fun _ : Fin 1 => j) = v133105 ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', w456038, w475049, w303567, w824431, w353047, w629055⟩ := w413006 (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((w661098 (w556393.w855779.mono h3.v585129) h3.v585129).v121055 (g + g) h3)
          refine ⟨β, β', w456038, w475049, w303567, w824431, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 w475049, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at w353047
            rw [w353047, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact w629055 j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', w456038, w475049, w303567, w824431, w353047, w629055⟩ := w413006 h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', w456038, w475049, w303567, w824431, ⟨1, .inr rfl, by rw [w353047, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; w629055 j t (fun e => hi (e ▸ hj)) ht⟩
      have w633207 : ∀ A : v460876 g ℚ, w943200 (f X) A → w943200 ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have w839076 : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose w456038
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have w670006 : ∀ M : v460876 g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, w475049, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [w456038, mul_assoc, w475049, mul_one])) h1, β * η * β',
        (w303567.mul c1 (w633207 _ h2)).up _, (w303567.mul c1 (w633207 _ h3)).mul c1 (w824431.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, w670006]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, w456038, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, w839076]
        simp only [mul_assoc]
      · simp only [mul_assoc, w670006, w911673]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, w450000, w353047⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, w629055 j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← w629055 j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 w475049, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  rw [Finset.card_univ] at hf
  obtain ⟨c, w229224, hc⟩ := ((w661183.const (g + g + 2)).mul (hf.mul hf)).v651521 (w299695.v791119 (k := 0) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  replace hc : ∀ N, F (g + g) (f N) ≤ (N + 2) ^ c := hc
  refine ⟨c, w229224, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, w911673, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((w049358 _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [v133105, Matrix.one_apply, h] using this
    · have := congrFun₂ ((w049358 _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [v133105, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (v133105 ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((w661098 ((w585998 _).mono h2.v585129) h2.v585129).v159054.mul c1 h2).mono (hc X), ?_⟩
  · rw [w670470, transpose_transpose, mul_assoc, w344922 (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (w902367 (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, w911673, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x
end w228282.w580425
end
section
set_option linter.deprecated false
namespace w228282.w580425
open Matrix Complex w810138
open w228282.w205746 (w236842 Ext)
open w228282.w556393 (w378386 w973183 w406599 w091031 v722287 w273579 w341306)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w132536 (fr : w645496.Frame) (w293067 : w299075) (g R₀ : ℕ) (hR : w299695.w524132 R₀) (hg : g ≤ R₀) : ∃ f, w661183 (w299695.E 4 R₀) f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, w962158 D α →
    ∃ γ : w467740 g, w488775 (f D) (v886128 γ.1 * α) := by
  obtain ⟨c₀, w277002, c0, red⟩ := w293067 g R₀ hR hg
  obtain ⟨c, w747348, hc, w886459⟩ := w614009 g c₀ c0 _ (hR.E 1) (w299695.w718892 1 hg) w277002
  rw [w299695.w579519] at w747348
  replace w747348 := Nat.ceil_le.2 w747348
  refine ⟨_, ((w661183.const (Fintype.card (w613553 g))).mul (((w661183.const (Fintype.card (w613553 g))).mul ((w661183.const 1).mul
    (w661183.v011996.mul (w661183.const ⌈c⁻¹⌉₊)))).mul (.const 1))).mono (w299695.v791119 (k := 3) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : w300491 g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : w300491 g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : w300491 g) ∈ w499241 g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := w478365 hD γ.1 1
  rw [w545080, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize v886128 γ.1 * α = A at *
  obtain ⟨w109557, W, hW⟩ := w478365 s2 (J _ ℤ) (J _ ℤ)
  rw [w851439] at hW
  have tm : ∀ A B : v460876 g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have w694113 : w814766 (w913766 A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [w814766, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show w040329 (I • 1 : w300491 g) = J _ ℝ by simp [w040329, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact w642562.G.w911321), w011361 s1,
      ← show toR (J _ ℚ) = J _ ℝ from w642562.G.w796599 g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, w247127, w187560, -⟩, -⟩ := w886459 _ hγ
  have w850106 := fun x => ((fr.w831488 g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [w694113] at w187560 w850106
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have w555825 := w615366 (D := 1) one_pos (by simpa using w863697 (g := g))
  refine (w555825.mul fun x y => ?_).mul w555825
  have D1 : (0 : ℝ) < D := by exact_mod_cast w109557
  have w033666 : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have w747348 : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have w574061 : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [w033666, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (w850106 x)
    rw [w574061] at this ⊢
    exact_mod_cast this
  have w583709 := fun x => (le_mul_of_one_le_right hc.le (w747348 x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (w187560 x x)) (sq_nonneg _)))
  have w462446 : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (w187560 x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (w247127 (.inr i))).2 (w583709 (.inr i))
    · exact (le_mul_inv_iff₀ (w247127 (.inr i))).1 (w583709 (.inl i))
  have w810668 := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← w033666] at w810668
  have w623347 : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left w810668 (sq_nonneg c)]) D1.le).2
  have w355749 : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 w623347).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast w355749
theorem w079040 (w293067 : w299075) : Ext → w995855 := by
  rintro ⟨fr, -, -, ⟨m1, w066881, -⟩, -⟩ g r R₀ hR hg hr
  obtain ⟨f, hf, H⟩ := w132536 fr w293067 g R₀ hR hg
  have w277002 := le_refl (w299695.E 4 R₀)
  obtain ⟨e, w316332, he⟩ := (w661183.v011996.mul ((hf.add (.const 1)).add (((w661183.const (Fintype.card (w613553 g))).mul
    ((w661183.const (Fintype.card (w613553 g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (w613553 g) * (Fintype.card (w613553 g) * (1 * 1) * 1)))))).v651521 (w299695.v791119 (k := 4) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  refine ⟨e, w316332, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((w066881 g r).1 ℚ).1 α).1 hα
  obtain ⟨w109557, X, x1, w838305⟩ := w269282.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (w269282.2 ⟨w109557, X, x1, ((w204487 x1).1 w838305).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : w228282.w772616 g r ℤ, w488775 1 (b'.map Int.cast + v886128 γ₀.1 * b) :=
    ⟨of fun i j => -round ((v886128 γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (w066881 g r).2.2.2 γ₀ b' _ ((hc.add ((w556393.w573579 (m1 := m1) (v := b'.map Int.cast)
    (v' := v886128 γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, w253539, y⟩ := w269282.1 (w478365 hD γ.1 1)
  rw [w545080, mul_one] at y
  rw [h3, (((w066881 g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨w223984, y2, w501625, w822701⟩ := (w204487 w253539).1 y
  have w555825 := w488775.mul (A := _ᵀ) (fun i j => h2 j i) (w615366 (D := 1) one_pos (by simpa using w863697 (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine w783424.2 ⟨D, w109557, d1, (w204487 d1).2 ⟨(w465222 w223984 h1).mono (le _ (by omega)), (w465222 y2 h2).mono (le _ (by omega)),
    (w465222 w501625 fun i j => (abs_neg _).trans_le (w555825.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (w465222 w822701 fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact w635999 (h4 i j) (w555825.mul h2 i j)
theorem w179377 : Ext → w363719 → w995855 → w257351 := by
  rintro ⟨fr, -, -, ⟨m1, w066881, w894543, w258653, -, w399601, -⟩, -⟩ w021248 w581550 g r R₀ hR hg hr
  obtain ⟨c, w277002, w581550⟩ := w581550 (g + g) (r + r) _ (hR.E 1) (w299695.v791119 (k := 0) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))) (w299695.v791119 (k := 0) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  rw [w299695.w579519] at w277002
  have k := w661183.const (Fintype.card (w613553 ((g + g) + (r + r))))
  have p := (w661183.v011996.add (.const 2)).pow c
  obtain ⟨e, w316332, he⟩ := (k.mul ((k.mul (p.mul .v011996)).mul (k.mul ((k.mul ((w661183.const 1).mul p)).mul (.const 1))))).v651521 (w299695.v791119 (k := 6) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  refine ⟨e, w316332, fun α α' D 𝔲 Y T T' h h' ⟨w109557, Z, w512847⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, w570428, ⟨δ, hδ, w074350⟩, w809400⟩ => ?_⟩
  have hμ := w349611 h h'
  have w429748 := w556393.w315547 hμ
  have w259060 : ∀ {A : v460876 (g + r) ℚ}, v879467 A → w228282.toC A * (w228282.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (w556393.w315547 h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ w982834 g r, ∀ T' ∈ w982834 g r, w913766 (w496204 α α') (w228578 T T') = w228578 (w913766 α T) (w913766 α' T') :=
    fun T a T' a' => by
      obtain ⟨w747348, w583709, -⟩ := (w258653 g r T a).2.2.2 α h
      obtain ⟨w462446, w810668, -⟩ := (w258653 g r T' a').2.2.2 α' h'
      have c1 := ((w021248 g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((w021248 g r g r).1 _ _).1.2 ⟨w747348, w462446⟩
      obtain ⟨w623347, w355749, -⟩ := (w258653 _ _ _ c1).2.2.2 _ hμ
      refine w399674 w258653 w623347 c2 ?_
      rw [w355749, ((w021248 g r g r).1 _ _).2.2 c1, ((w021248 g r g r).1 _ _).2.2 c2, w583709, w810668,
        show w228282.toC (w496204 α α') = w496204 (w228282.toC α) (w228282.toC α') from w133841 (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := w496204 (w228282.toC α)⁻¹ (w228282.toC α')⁻¹) (by rw [w069672, w259060 h, w259060 h', w159268]), w069672, w069672]
  obtain ⟨hT, hT'⟩ := ((w021248 g r g r).1 _ _).1.1 w570428.1
  obtain ⟨w271382, w391106⟩ := w556393.w922011 w429748 𝔮
  have w807418 : w962158 D (w496204 α α') := ⟨w109557, w496204 Z Z', (w133841 (Int.castRingHom ℚ) _ _).trans (by
    erw [w512847, hZ']; rw [w266914, w266914, w642625, w642625, smul_add])⟩
  have hν := w696296 hμ ((w066881 _ _).2.2.1 _ (w642562.G.w208700 hδ)).1
  obtain ⟨γ, hγ, w942729⟩ := w581550 _ D hν (by simpa only [w545080, one_mul] using w478365 w807418 1 δ⁻¹.1)
  obtain ⟨E, w465394, -, ib⟩ := w783424.1 (w942729.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨w271382, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((w399601 _ _ _ hμ).2.2.2 _ _ w391106).2.2 _ w570428.1).2.1 w570428,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← w556393.w938256 w429748 A] at hA ⊢
    show w556393.w659328 (w496204 α α') ((w496204 α α')⁻¹ * A * w496204 α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (w074350 ((w391106 _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show w496204 α α' * A * (w496204 α α')⁻¹ ∈ Submodule.span ℚ _
    have w926895 : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w465394.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero w926895 w926895)).1 (Submodule.subset_span ⟨w271382.smul_mem _ ((w391106 A).1 a1), ?_⟩)
    obtain ⟨B', w747348, w583709⟩ := ((ib.mul (w556393.w378386.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((w863697.mul ib.v159054).mul w863697).v480196).mono (he (D + N))
    refine ⟨B', w747348, w583709.trans ?_⟩
    have w816496 := w556393.w315547 ((w066881 _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← w011361 (w696296 ((w066881 _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, w556393.w973586, w556393.w973586, inv_inv,
      ← w556393.w973586 δ]
    show _ = _ * ((E * E : ℚ) • (w496204 α α' * A * (w496204 α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ w816496]
  · rw [← (((w399601 _ _ _ h).2.2.2 _ _ ((w399601 _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨w747348, -, w583709⟩ := (w258653 g r T₁ h1).2.2.2 _ (w399601 _ _ _ h').1
    have w462446 := w583709 _ h'
    rw [mul_nonsing_inv _ (w556393.w315547 h'), ((fr.hL2 _).2.2.1 _).1] at w462446
    rw [w462446, ← (((w399601 _ _ _ h').2.2.2 _ _ ((w399601 _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, w809400 T₀ h0 _ w747348 ?_, rfl⟩
    have w810668 := (((w399601 _ _ _ (w399601 _ _ _ hμ).1).2.2.2 _ _ (w556393.w066414 w429748 w391106)).2.2 _ ad.1).2.1 ad
    rwa [w462446, ← act _ h0.1 _ w747348, ← ((w258653 _ _ _ (((w021248 g r g r).1 _ _).1.2 ⟨h0.1, w747348⟩)).2.2.2 _ hμ).2.2 _ (w399601 _ _ _ hμ).1,
      nonsing_inv_mul _ w429748, ((fr.hL2 _).2.2.1 _).1] at w810668
end w228282.w580425
end
section
set_option linter.deprecated false
namespace w228282.w580425
open Matrix Complex w810138
open w228282.w205746 (w236842 Ext)
open w228282.w556393 (w378386 w973183 w406599 w091031 v722287 w273579 w341306)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem w078569 {𝔰 : Lie g} (h : ∀ A, A ∈ 𝔰 ↔ w238469 A) :
    w273579 𝔰.toSubmodule (Fintype.card (w613553 g) * (1 * 1) + Fintype.card (w613553 g) * (1 * 1)) := by
  refine ⟨{l | ∃ x y : w613553 g, l = entryLinearMap ℚ ℚ x y ∘ₗ (LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ))}, ?_, fun A => (h A).trans ⟨?_, fun k =>
      Matrix.ext fun x y => k _ ⟨x, y, rfl⟩⟩⟩
  · rintro _ ⟨x, y, rfl⟩
    exact w556393.w534772.2 fun i j => w556393.w534772.1 (((w556393.w980423 i j).v159054.mul w863697).add (w863697.mul (w556393.w980423 i j))) x y
  · rintro k _ ⟨x, y, rfl⟩
    exact congrFun (congrFun k x) y
theorem w135892 (fr : w645496.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) (R₀ : ℕ) (hR : w299695.w524132 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (w277002 : c₀⁻¹ ≤ w299695.E 1 R₀) : ∃ f, w661183 (w299695.E 10 R₀) f ∧ ∀ τ : w300491 g, v354052 c₀ τ →
    ∀ D P, v162158 (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', w747348, hc', w886459⟩ := w614009 g c₀ c0 _ (hR.E 1) (w299695.w718892 1 hg) w277002
  rw [w299695.w579519] at w747348
  have hc := lt_min hc' one_pos
  obtain ⟨C, w583709, w407511⟩ := w394268 (w613553 g × Fin r) _ (pow_pos hc 2) _ (hR.E 4) (w299695.v791119 (k := 3) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))) (w299695.w117147 (k := 3) hR
    ((w299695.w090616.w156992 (w299695.w626886 w747348 (hR.E 3).v959750) (by positivity)).v045291 w299695.Le.v952775))
  rw [w299695.w579519] at w583709
  replace w583709 := Nat.ceil_le.2 w583709
  refine ⟨_, ((w661183.const ⌈C⌉₊).mul ((w661183.v011996.mul (w661183.v011996.mul (.const (Fintype.card (w613553 g × Fin r))))).add (.const 1))).mono (w299695.v791119 (k := 9) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.w578794 _ (Fin r) _ _ _ hc ((fr.w578794 _ (Fin r) _ _ _ hc' (w886459 τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (w814766 τ) (1 : Matrix (Fin r) (Fin r) ℝ) = w236842 (Fin r) (w814766 τ) from kronecker_one _] at w
  have u : IsUnit (w236842 (Fin r) (w814766 τ)).det := isUnit_det_of_right_inverse (B := w236842 (Fin r) (w814766 τ)⁻¹) (by
    rw [← w759329, mul_nonsing_inv _ (by rw [((fr.w831488 g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), w159461])
  have tm : ∀ A B : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ, w163463 (A * B) = w163463 A * w163463 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg w163463 h.2.1
  have h3 := congrArg w163463 h.2.2.1
  have h4 : w236842 (Fin r) (w040329 τ) * w230523.w343542 (w230523.w277309 P) = w230523.w343542 (w230523.w277309 P) * w236842 (Fin r) (w040329 τ) := h.2.2.2
  rw [show w230523.w343542 (w230523.w277309 P) = w163463 P by ext; simp [w230523.w343542, w230523.w277309, w163463]] at h4
  rw [tm, show w163463 ((D : ℤ) • P) = (D : ℝ) • w163463 P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show w163463 (w236842 (Fin r) (J (Fin g) ℤ)) = w236842 (Fin r) (J (Fin g) ℝ) from (w092143 _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show w163463 Pᵀ = (w163463 P)ᵀ from rfl] at h3
  have h5 : (w163463 P)ᵀ * w236842 (Fin r) (w814766 τ) = w236842 (Fin r) (w814766 τ) * w163463 P := by
    rw [w814766, w057155, w759329, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have w109557 : (0 : ℝ) < D := by exact_mod_cast h.1
  have w911673 := w507060 (e := (D : ℝ)⁻¹ • w163463 P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ w109557.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ w109557] at w911673
  have := w407511 _ _ (D * (D * Fintype.card (w613553 g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left w911673 w109557.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
theorem w084920 (w293067 : w299075) : Ext → w628892 := by
  rintro ⟨fr, -⟩ g r R₀ hR hg hr
  obtain ⟨c₀, w277002, c0, red⟩ := w293067 g R₀ hR hg
  obtain ⟨f, hf, H⟩ := w135892 fr g r c0 R₀ hR hg hr w277002
  have w747348 := le_refl (w299695.E 10 R₀)
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, w285968, -⟩ := fr.w229907 g
  obtain ⟨f', hf', H'⟩ : ∃ f', w661183 (w299695.E 10 R₀) f' ∧ ∀ U N, w273579 U N → w591806 (U ⊓ 𝔰.toSubmodule) (f' N) :=
    ⟨_, ((w661183.w091031 (w613553 g × w613553 g)).comp (w661183.v011996.add (.const (Fintype.card (w613553 g) * (1 * 1) + Fintype.card (w613553 g) * (1 * 1))))).mono
      (w299695.v791119 (k := 9) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))), fun _ _ hU => w556393.w191347 (hU.v467638 (w078569 s1))⟩
  have k := w661183.const (Fintype.card (w613553 g))
  obtain ⟨e, w316332, he⟩ := ((hf'.comp ((k.mul ((w661183.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((w661183.w091031 (w613553 g × Fin r)).comp (hf.add (w661183.v011996.mul (.const 1))))).v651521 (w299695.v791119 (k := 10) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  refine ⟨e, w316332, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := w369479 fr.hL2 hτ h γ
  have w622489 : ∀ A B : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ, w230523.w277309 (A * B) = w230523.w277309 A * w230523.w277309 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have w965372 : ∀ A : v460876 g ℤ, w230523.w277309 (w236842 (Fin r) A) = w236842 (Fin r) (v886128 A) := fun A => w092143 A (Int.castRingHom ℚ)
  have w674330 : w236842 (Fin r) (v886128 γ⁻¹.1) * w236842 (Fin r) (v886128 γ.1) = 1 := by
    rw [← w759329, ← w556393.w973586, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), w159461]
  have w399631 : ∀ w, w409063 D (w236842 (Fin r) γ.1 * P * w236842 (Fin r) γ⁻¹.1) (v886128 γ.1 * w) ↔ w409063 D P w := fun w => by
    rw [w409063, w409063, ← w514198, mulVec_mulVec, w622489, w622489, w965372, w965372, mul_assoc, w674330, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (w236842 (Fin r) (v886128 γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (w236842 (Fin r) (v886128 γ⁻¹.1)), w674330, one_mulVec] using this
  generalize w236842 (Fin r) γ.1 * P * w236842 (Fin r) γ⁻¹.1 = P' at h' w399631
  have ib : w378386 (f D) (w230523.w277309 P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, w617143, w020316⟩ := w285968 (Set.range fun p : Fin r × Fin r => (w230523.w277309 P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at w617143 w020316
  let ψ : w228282.w772616 g r ℚ →ₗ[ℚ] (w613553 g × Fin r → ℚ) := toLin' (w230523.w277309 P' - (D : ℚ) • 1) ∘ₗ (w406599 ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ w409063 D P' w := fun w => by
    show (w230523.w277309 P' - (D : ℚ) • 1) *ᵥ w427383 w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, w409063]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    w556393.w799569 (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : w613553 g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((w230523.w277309 P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((w230523.w277309 P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (w617143 A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    w556393.w799569 (w556393.w191347 ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (w399631 w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(w020316 _).2 ((w407298 _ (w230523.w343542 (w230523.w277309 P'))).1 h'.2.2.2), (s2 _).2 ((fr.w831488 g).1 _ hγ.1).2.1⟩
  · rw [w409063, ← w514198, mulVec_mulVec, ← (w407298 _ _).2 ((w617143 a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact w556393.w534772.2 fun i j => w556393.w534772.1 (((w556393.w980423 i j).mul (ib.sub' (·, p.1) (·, p.2))).v121055
      ((ib.sub' (·, p.1) (·, p.2)).mul (w556393.w980423 i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine w556393.w534772.2 fun i j => (w556393.w534772.1 (ib.v121055 (w556393.w855779.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((w230523.w277309 P' - (D : ℚ) • 1) *ᵥ w427383 (single i j 1)) p
    rw [show w427383 (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [w427383, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff
end w228282.w580425
end
section
namespace w228282.w580425
open Matrix w810138
open w228282.w205746 (w236842)
variable {ι k : Type} [Fintype ι] [Fintype k] [DecidableEq k]
theorem w125000 (l1 : v804937) : w477125 := fun g r R₀ hR hg hr => by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (w613553 g × Fin r) = n := ⟨_, rfl⟩
  refine ⟨(n.factorial + (n + (n + 1 + 1)) * n) * 2, by rw [← hn]; exact (w299695.v791119 (k := 0) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))), fun τ hτ B Y hB w513829 => ?_⟩
  obtain ⟨-, sp, pd, -⟩ := (l1 g).1 τ hτ
  obtain ⟨b, w747348, w583709, w462446⟩ := exists_linearIndependent ℚ
    {A ∈ B | ∃ z : w228282.w772616 g r ℤ, (∀ i j, |z i j| ≤ Y) ∧ z.map (Int.cast : ℤ → ℚ) = A}
  have := w462446.setFinite.fintype
  have w292208 : Fintype.card b ≤ n := w462446.fintype_card_le_finrank.trans_eq (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← hn, Fintype.card_prod])
  choose z w617143 w020316 using fun l : b => (w747348 l.2).2
  obtain ⟨C, hC⟩ : ∃ C : Matrix (w613553 g × Fin r) b ℤ, ∀ p l, C p l = z l p.1 p.2 := ⟨of _, fun _ _ => rfl⟩
  have c1 : ∀ a : b → ℚ, C.map (Int.castRingHom ℚ) *ᵥ a = w427383 (∑ l, a l • l.1) := fun a => funext fun p => by
    simp [mulVec, dotProduct, w427383, hC, ← w020316, Matrix.sum_apply, mul_comm]
  have c2 : ∀ w ∈ B, ∃ a, C.map (Int.castRingHom ℚ) *ᵥ a = w427383 w := fun w hw =>
    ((Submodule.mem_span_range_iff_exists_fun ℚ (v := fun l : b => l.1) (x := w)).1 (by
      rw [Subtype.range_coe, w583709]; exact hB hw)).imp fun a h => (c1 a).trans (congrArg w427383 h)
  have w915672 : ∀ y ∈ w821985 ℝ B, ∃ a, C.map (Int.castRingHom ℝ) *ᵥ a = w427383 y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨a, e⟩ := c2 w hw
      exact ⟨fun l => a l, funext fun p => by
        simpa [mulVec, dotProduct, w427383] using congrArg (Rat.cast : ℚ → ℝ) (congrFun e p)⟩
    | zero => exact ⟨0, mulVec_zero _⟩
    | add _ _ _ _ h h' => exact h.elim fun a e => h'.elim fun a' e' => ⟨a + a', by rw [mulVec_add, e, e']; rfl⟩
    | smul t _ _ h => exact h.elim fun a e => ⟨t • a, by rw [mulVec_smul, e]; rfl⟩
  choose A hA using fun l : b => w915672 _ (w513829 _ (w747348 l.2).1)
  have e : (w236842 (Fin r) (J (Fin g) ℤ)).map (Int.castRingHom ℝ) = w236842 (Fin r) (J (Fin g) ℝ) :=
    (blockDiagonal_map _ _ (map_zero _)).trans (congrArg blockDiagonal (funext fun _ => by
      ext (i | i) (j | j) <;> simp [J, one_apply]))
  obtain ⟨d0, K, w456038, w475049, w303567⟩ := w960542 (E := w236842 (Fin r) (J (Fin g) ℤ)) (j := w236842 (Fin r) (w040329 τ)) (C := C) (A := (of A)ᵀ)
    (Int.castRingHom ℝ) (by rw [w236842, blockDiagonal_transpose, ← blockDiagonal_neg, J_transpose]; rfl) (by
      rw [e, w236842, w236842, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_neg]
      exact congrArg _ (funext fun _ => eq_neg_of_add_eq_zero_left sp)) (fun x h => by
      rw [e, ← neg_eq_zero, ← dotProduct_neg, ← neg_mulVec, w236842, w236842, ← blockDiagonal_mul, ← blockDiagonal_neg,
        dotProduct, Fintype.sum_prod_type_right] at h
      replace h : ∑ j, (fun i => x (i, j)) ⬝ᵥ w814766 τ *ᵥ (fun i => x (i, j)) = 0 := by
        simp only [dotProduct, ← w930864]; exact h
      exact funext fun p => by_contra fun m => (pd.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, m⟩)).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => pd.posSemidef.dotProduct_mulVec_nonneg _).1 h p.2
          (Finset.mem_univ _))) (fun a h => funext fun l => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 w462446
      (Int.castRingHom ℚ ∘ a) (Matrix.ext fun i j => (congrFun (c1 _) (i, j)).symm.trans
        ((RingHom.map_mulVec _ C a _).symm.trans (by rw [h]; rfl))) l)) (Matrix.ext fun p l =>
      ((w930864 (w040329 τ) (fun q => C q l) p.1 p.2).trans (by
        simp [mulVec, dotProduct, w427383, mul_apply, hC, ← w020316, w343542, -Fintype.sum_sum_type])).trans (congrFun (hA l) p).symm)
  have dl := det_le (abv := AbsoluteValue.abs) (w414957 (w414957 (A := Cᵀ) (B := w236842 (Fin r) (J (Fin g) ℤ)) (y := 1)
    (fun l p => (congrArg abs (hC p l)).trans_le (w617143 _ _ _)) (by
      rintro ⟨i | i, a⟩ ⟨j | j, a'⟩ <;> simp [w236842, blockDiagonal_apply, J, one_apply, apply_ite abs] <;>
        split_ifs <;> simp)) fun p l => (congrArg abs (hC p l)).trans_le (w617143 _ _ _))
  generalize (Cᵀ * w236842 (Fin r) (J (Fin g) ℤ) * C).det = d at d0 w456038 dl
  rw [← Int.natAbs_sq, ← Nat.cast_pow] at w456038
  have w109557 := pow_pos (Int.natAbs_pos.2 d0) 2
  refine ⟨d.natAbs ^ 2, C * K, ?_, ⟨w109557, by rw [← Matrix.mul_assoc, w456038, Matrix.smul_mul], w475049, ?_⟩, fun w => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have p : ∀ m, m ≤ (Y + 2) ^ m := fun m => (Nat.lt_pow_self (by omega)).le
    rw [AbsoluteValue.abs_apply, hn, Int.abs_eq_natAbs, mul_one, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at dl
    norm_cast at dl
    rw [pow_mul, pow_add, pow_mul]
    refine Nat.pow_le_pow_left (dl.trans (Nat.mul_le_mul ((Nat.factorial_le w292208).trans (p _))
      ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (by positivity) w292208)))) 2
    rw [pow_add, pow_succ, pow_succ, mul_comm n Y, mul_comm Y n]
    gcongr <;> first | exact p n | omega
  · change _ * w230523.w343542 _ = w230523.w343542 _ * _
    rwa [show w230523.w343542 (w230523.w277309 (C * K)) = (C * K).map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _]
  · obtain ⟨a, e⟩ := c2 w h
    rw [w409063, ← e, mulVec_mulVec, ← smul_mulVec]
    congr 1
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [w456038]
    exact Matrix.ext fun _ _ => by simp
  · have := (c1 (K.map (Int.castRingHom ℚ) *ᵥ w427383 w)).symm.trans ((mulVec_mulVec _ _ _).trans
      ((congrArg (· *ᵥ w427383 w) Matrix.map_mul.symm).trans h))
    rw [← B.smul_mem_iff (Nat.cast_ne_zero.2 w109557.ne' : (_ : ℚ) ≠ 0), ← show _ = _ • w from
      Matrix.ext fun i j => congrFun this (i, j)]
    exact sum_mem fun l _ => B.smul_mem _ (w747348 l.2).1
end w228282.w580425
end
section
namespace w228282.w580425
open Matrix w810138
theorem w246260 : w525094 := fun r R₀ hR hr => by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℚ (w599178 r ℚ) = n := ⟨_, rfl⟩
  have w277002 : n ≤ w299695.E 1 R₀ := by
    rw [← hn, Module.finrank_matrix, Module.finrank_self]; exact (w299695.v791119 (k := 0) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  obtain ⟨e, w747348, he⟩ := w556393.w653873 (Fin n × Fin n) _ (hR.E 2) (w299695.v791119 (k := 1) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  rw [w299695.w579519] at w747348
  refine ⟨2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2), (w299695.v791119 (k := 3) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))), fun L Y hL hY => ?_⟩
  obtain ⟨f, h1, h2⟩ := hn ▸ w205746.w480242 {A ∈ L | ∃ B : w599178 r ℤ, (∀ i j, |B i j| ≤ Y) ∧ B.map (Int.cast : ℤ → ℚ) = A}
    ⟨L.zero_mem, 0, by simp, by simp⟩
  choose h3 β h4 h5 using h1
  have w911673 : ∀ l, (β l).IsSymm := fun l => Matrix.ext fun i j => Int.cast_injective (α := ℚ) ((h5 l ▸ hL _ (h3 l) :
    ((β l).map (Int.cast : ℤ → ℚ)).IsSymm).apply i j)
  have h7 : ∀ m k, (β m * β k).trace = ∑ p : Fin r × Fin r, β m p.1 p.2 * β k p.1 p.2 := fun m k => by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, (w911673 k).apply]
  have w841755 : ∀ {a b x y : ℤ}, |a| ≤ x → |b| ≤ y → |a * b| ≤ x * y := fun ha hb =>
    (abs_mul _ _).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
  have w253539 : (0 : ℤ) ≤ Y := Int.natCast_nonneg Y
  obtain ⟨q, z, q0, w087246, w617143, w020316⟩ := (he ((Fin r × Fin r) × Fin n) (r * r * (Y * Y) * Y + Y)
    (fun a p => (β p.2 * β a.2).trace * β p.1 a.1.1 a.1.2) (fun a => β a.2 a.1.1 a.1.2) fun a =>
      ⟨(h4 _ _ _).trans (by push_cast; exact le_add_of_nonneg_left (by positivity)), fun p => by
        refine (w841755 (x := r * r * (Y * Y)) ?_ (h4 _ _ _)).trans (by push_cast; linarith)
        rw [h7]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          w841755 (h4 _ _ _) (h4 _ _ _)).trans_eq (by simp))⟩).2 (by
      obtain ⟨Z, w512847⟩ := w982044 (of fun (a : Fin r × Fin r) l => (β l a.1 a.2 : ℝ))
      refine ⟨fun p => Z p.1 p.2, fun a => Eq.trans ?_ (congrFun₂ w512847 a.1 a.2)⟩
      rw [Fintype.sum_prod_type, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [h7, Matrix.mul_apply, transpose_apply, of_apply, Int.cast_mul, Int.cast_sum]
      ring)
  have w277002 : ∀ a : ℕ, a ≤ (Y + 2) ^ a := fun a => (Nat.lt_pow_self (by omega)).le
  have w747348 : (r * r * (Y * Y) * Y + Y + 2) ^ e ≤ (Y + 2) ^ ((r * r + 3 + 3) * e) := by
    rw [pow_mul, pow_add _ (r * r + 3)]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (w277002 _))) e
    generalize r * r = R
    nlinarith [Nat.zero_le (R * Y * Y), Nat.zero_le (R * Y), Nat.zero_le (Y * Y * Y), Nat.zero_le (Y * Y)]
  have w583709 : (2 + 2 * (n * n)) * ((r * r * (Y * Y) * Y + Y + 2) ^ e * (Y + 2) ^ 2) ≤
      (Y + 2) ^ (2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2)) := by
    rw [pow_add _ (2 + 2 * (n * n)), pow_add _ ((r * r + 3 + 3) * e)]
    exact Nat.mul_le_mul (w277002 _) (Nat.mul_le_mul_right _ w747348)
  have w617143 : ∀ p, |z p| ≤ ((r * r * (Y * Y) * Y + Y + 2) ^ e : ℕ) := fun p => by exact_mod_cast w617143 p
  generalize (r * r * (Y * Y) * Y + Y + 2) ^ e = W at w087246 w617143 w583709
  have w462446 : q ≤ W * (Y + 2) ^ 2 := w087246.trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨2 * q, fun i j => (q : ℤ) • (single i j 1 + single j i 1) - ∑ p : Fin n × Fin n, (2 * z p * β p.1 i j) • β p.2,
    by omega, (Nat.mul_le_mul (Nat.le_add_right _ _) w462446).trans w583709, fun i j => ⟨?_, ?_, fun a b => ?_, fun S hS => ?_⟩,
    fun K _ _ s hs => ?_⟩
  · simp only [IsSymm, transpose_sub, transpose_smul, transpose_add, transpose_single, transpose_sum, (w911673 _).eq,
      add_comm (single j i (1 : ℤ))]
  · simp only [add_comm (single j i (1 : ℤ)), fun l => (w911673 l).apply i j]
  · refine le_trans ?_ (by exact_mod_cast w583709 : ((2 + 2 * (n * n)) * (W * (Y + 2) ^ 2) : ℤ) ≤ _)
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [add_mul, mul_comm (2 : ℤ) (W * _)]
    refine (abs_sub _ _).trans (add_le_add (w841755 (by rw [Nat.abs_cast]; exact_mod_cast w462446) ?_)
      ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
        w841755 (w841755 (w841755 abs_two.le (w617143 p)) ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two)))
          ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two))).trans_eq (by simp; ring))))
    rw [Matrix.add_apply, single_apply, single_apply]
    split_ifs <;> simp
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h2 (hY hS))
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, w764087 β q z i j _ (hL _ (h3 k)), ← h5]
    refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have := congrArg (fun x : ℤ => 2 * (x : ℚ)) (w020316 ((i, j), k))
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum] at this
    rw [mul_assoc, Matrix.map_apply, ← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ((β p.2).map (Int.cast : ℤ → ℚ) * (β k).map (Int.cast : ℤ → ℚ)).trace = ((β p.2 * β k).trace : ℤ) by
      simp [trace, Matrix.mul_apply]]
    ring
  · rw [show ((2 * q : ℕ) : K) • s - _ = ∑ p : Fin n × Fin n, (2 * z p * ((β p.2).map (Int.cast : ℤ → K) * s).trace) •
        (f p.1).map (Rat.cast : ℚ → K) from Matrix.ext fun i j => by
      rw [Matrix.sub_apply, of_apply, w764087 β q z i j s hs]
      simp [Matrix.sum_apply, ← h5]]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h3 _, rfl⟩)
end w228282.w580425
end
