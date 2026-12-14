module
public import P.M38007

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V.w618655 w439130.V.w564828

namespace w188597

lemma w764538 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : G' ≤ G) (hg : w950587 x V U G) : w950587 x V U G' := by
  obtain ⟨o, hf, hG, ho⟩ := hg
  exact ⟨o, hf, h.trans hG, ho⟩

lemma w874242 {a b : ℕ} (k : ℕ) (h : a ≤ b) : w353121 a k ≤ w353121 b k :=
  Nat.pow_le_pow_left (by omega) k

lemma w514979 {𝒢 : Germ ℚ} {a X L L' : ℕ} {J : ℝ} (h : 𝒢.w262278 a X L L' J) : 0 ≤ J := by
  obtain ⟨-, -, -, hX, m, hm, -⟩ := h
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) hm

lemma w254837 (w064394 : w311652) {𝒢 : Germ ℚ} {a X L L' a₁ L₁ L₁' : ℕ} {J : ℝ}
    (h : 𝒢.w262278 a X L L' J) (hs : 𝒢.s ≤ a₁) (ha : a₁ ≤ L₁) (hL : 0 < L₁) (hL' : L₁' ≤ L') :
    𝒢.w262278 a₁ X L₁ L₁' J :=
  (((w064394 ℚ 𝒢 a X L).2.2.2.2.2.2 L' J h).2 a₁ L₁ L₁' hs ha hL).1 hL'

lemma w604569 (w064394 : w311652) {𝒢 : Germ ℚ} {a a₂ X L L₂ : ℕ} {J : ℝ} {ι β : Type} [Fintype ι]
    [Fintype β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (ha : a ≤ a₂) (hL : L ≤ L₂) (hX : 1 ≤ X) (w513829 : 0 ≤ J) (h : 𝒢.w972198 a X L J f v u) :
    𝒢.w972198 a₂ X L₂ J f v u := by
  obtain ⟨⟨⟨hc, hf⟩, hsum⟩, hli, ⟨⟨w731994, w012822⟩, hcard⟩, hinv⟩ := h
  have mono : ∀ g, 𝒢.w799124 X L g → 𝒢.w799124 X L₂ g := fun g hg => (w064394 ℚ 𝒢 a X L).1 X L₂ g hX le_rfl hL hg
  refine ⟨⟨⟨hc.trans ha, fun l => ⟨mono _ (hf l).1, (hf l).2⟩⟩, hsum.trans ?_⟩, hli,
    ⟨⟨w731994, fun b i => mono _ (w012822 b i)⟩, hcard⟩, hinv⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) w513829

lemma w594740 (w952475 : w702182) {𝒢 : Germ ℚ} {ι β : Type} [Fintype β] [DecidableEq β] {r m : ℕ}
    (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) {G : ℝ}
    (h : 𝒢.w979768 f v u G) : 𝒢.w979768 (Sum.elim f f') v u G :=
  w952475.1 ι (ι ⊕ Fin m) (Fin r) (Fin r) β β (𝒢.z.val ∘ Sum.elim f f') Sum.inl (𝒢.w581994 v f) (𝒢.w581994 u f)
    (𝒢.w581994 v (Sum.elim f f')) (𝒢.w581994 u (Sum.elim f f')) 1 0 1 (Equiv.refl β) G G le_rfl
    (by rw [Matrix.one_mul]; rfl) (by rw [Matrix.zero_mul, zero_add, Matrix.one_mul]; rfl) (by simp) h

lemma w180133 {𝒢 : Germ ℚ} {ι : Type} {m : ℕ} (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K)
    (h : LinearIndependent ℚ (𝒢.w581994 𝒢.D f).row) : LinearIndependent ℚ (𝒢.w581994 𝒢.D (Sum.elim f f')).row :=
  LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ Sum.inl) h

lemma w032824 {n r k : ℕ} {J : ℝ} (hr : r ≤ n) (w513829 : 0 ≤ J) :
    ((n : ℝ) + 2) ^ 2 * J / k ≤
      (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k + min (-(J / k)) (r * -(J / k)) - 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg w513829 (Nat.cast_nonneg k)
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have w159613 : -((r : ℝ) + 1) * (J / k) ≤ min (-(J / k)) (r * -(J / k)) :=
    le_min (by nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) ht]) (by nlinarith)
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hr') ht, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ht]

lemma w318179 (n k : ℕ) {J : ℝ} (w513829 : 0 ≤ J) : 2 * J / k ≤ ((n : ℝ) + 2) ^ 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg w513829 (Nat.cast_nonneg k)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ht

end w188597

open w188597 in
theorem w018178 : w188597 := by
  intro w952475 w064394 w976806 w413696 w350877 w622990 n
  induction n with
  | zero => intro 𝒢 a k X L r J ι β _ _ _ f v u hr; exact absurd hr (Nat.not_lt_zero r)
  | succ n ih =>
  intro 𝒢 a k X L r J ι β _ _ _ f v u hr hk hka w390116 w813786 hQ
  have hrn : r ≤ n := Nat.lt_succ_iff.mp hr
  have w513829 : 0 ≤ J := w514979 w390116
  have hs : 𝒢.s ≤ a := w390116.1
  have w262360 : 0 < L := w390116.2.2.1
  have hX : 1 ≤ X := by have := w390116.2.2.2.1; omega
  set a' := up n a
  set b := up n a'
  set S := w314825 n b ^ 4
  have w988971 : a ≤ a' := (w976806.1 n n a a le_rfl le_rfl).1
  have w339526 : a' ≤ b := (w976806.1 n n a' a' le_rfl le_rfl).1
  have w476085 : up r a ≤ a' := (w976806.1 r n a a hrn le_rfl).2.1
  have w518161 : up r a' ≤ b := (w976806.1 r n a' a' hrn le_rfl).2.1
  have w418262 : b ≤ S := (w976806.1 n n b b le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)
  have hsym : w314825 r a' ^ 4 ≤ S :=
    Nat.pow_le_pow_left (w976806.1 r n a' b hrn w339526).2.2.2.1 4
  have w155656 : 0 < v490912 n b := (w976806.1 n n b b le_rfl le_rfl).2.2.2.2.1
  have w547128 : a' ≤ S := w339526.trans w418262
  set L₁ := S * L with hL₁
  set L₂ := L₁ + w353121 a' 7 with hL₂
  have w321307 : S ≤ L₁ := Nat.le_mul_of_pos_right S w262360
  have w002215 : S ≤ L₂ := w321307.trans (Nat.le_add_right _ _)
  have w609993 : 0 < L₁ := by omega
  have w560155 : 0 < L₂ := by omega
  set c := 1000 * (S + 1) with hc
  set Y := w353121 S 13 * v490912 n b with hY
  set A := w353121 b 10 * v490912 n b with hA
  have w098827 : v490912 (n + 1) a = Y ^ (2 * n + 6) := rfl
  have w128125 : ∀ j, w353121 S j = c ^ j := fun j => rfl
  have hSc : S ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have w826078 : w353121 b 10 ≤ c ^ 10 := (w874242 10 w418262).trans (w128125 10).le
  have w274382 : w353121 a' 7 ≤ c ^ 7 := (w874242 7 w547128).trans (w128125 7).le
  have w934791 : v490912 n b ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hY' : Y = c ^ 13 * v490912 n b := by rw [hY, w128125]
  clear_value a' b S c Y A L₁ L₂
  subst hY' hA
  clear hY
  have w722820 : 1 ≤ c ^ 13 * v490912 n b := Nat.mul_pos (Nat.pow_pos hc1) w155656
  have w011414 : c ^ 8 ≤ c ^ 13 * v490912 n b :=
    (Nat.pow_le_pow_right hc1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ w155656)
  have w797287 : w353121 b 10 * v490912 n b ≤ c ^ 13 * v490912 n b :=
    Nat.mul_le_mul_right _ (w826078.trans (Nat.pow_le_pow_right hc1 (by norm_num)))
  have w921561 : L₂ ≤ c ^ 8 * L := by
    have h1 : S * L ≤ c ^ 7 * L := Nat.mul_le_mul_right _ (hSc.trans (Nat.le_self_pow (by norm_num) c))
    have h2 : w353121 a' 7 ≤ c ^ 7 * L := w274382.trans (Nat.le_mul_of_pos_right _ w262360)
    have h3 : 2 * (c ^ 7 * L) ≤ c ^ 8 * L := by
      calc 2 * (c ^ 7 * L) ≤ c * (c ^ 7 * L) := Nat.mul_le_mul_right _ (by omega)
        _ = c ^ 8 * L := by rw [pow_succ' c 7, mul_assoc]
    omega
  have w780414 : ∀ j, j ≤ 2 * n + 6 → (c ^ 13 * v490912 n b) ^ j * L ≤ v490912 (n + 1) a * L := fun j hj => by
    rw [w098827]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w722820 hj)
  have w734852 : 𝒢.w262278 a' X L₁ (L₁ + w353121 a' 7) J := by
    refine w254837 w064394 w390116 (hs.trans w988971) (w547128.trans w321307) w609993 ?_
    rw [← hL₂]
    calc L₂ ≤ c ^ 8 * L := w921561
      _ ≤ (c ^ 13 * v490912 n b) ^ 1 * L := Nat.mul_le_mul_right _ (by rw [pow_one]; exact w011414)
      _ ≤ _ := w780414 1 (by omega)
  have w723562 : 𝒢.w972198 a X L₁ J f v u :=
    w604569 w064394 le_rfl (hL₁ ▸ Nat.le_mul_of_pos_left L (by omega)) hX w513829 w813786
  rcases w413696 𝒢 a a' k X L₁ r J ι β f v u hk hka w476085 w734852 w723562 with hSA | hAlg
  ·
    rw [← hL₂] at hSA
    obtain ⟨m, f', w397415, w045178⟩ := hSA
    have w285371 : 𝒢.w972198 a' X L₂ J (Sum.elim f f') v u := by
      obtain ⟨-, hli, hbasis, hinv⟩ := w604569 (L₂ := L₂) w064394 w988971 (by omega) hX w513829 w723562
      exact ⟨w397415, w180133 f f' hli, hbasis, hinv⟩
    have w442415 : 𝒢.w262278 b X L₂ ((w353121 b 10 * v490912 n b) ^ (2 * r + 3) * L₂) J := by
      refine w254837 w064394 w390116 (hs.trans (w988971.trans w339526)) (w418262.trans w002215) w560155 ?_
      calc (w353121 b 10 * v490912 n b) ^ (2 * r + 3) * L₂ ≤
            (c ^ 13 * v490912 n b) ^ (2 * r + 3) * ((c ^ 13 * v490912 n b) * L) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left w797287 _) (w921561.trans (Nat.mul_le_mul_right _ w011414))
        _ = (c ^ 13 * v490912 n b) ^ (2 * r + 3 + 1) * L := by rw [← mul_assoc, ← pow_succ]
        _ ≤ _ := w780414 _ (by omega)
    have w736210 : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k :=
      div_nonneg (mul_nonneg (sq_nonneg _) w513829) (Nat.cast_nonneg k)
    have hΛ : -J ≤ -(J / k) := neg_le_neg (div_le_self w513829 (by exact_mod_cast hk))
    obtain ⟨𝒢', X', L', m', r', b', f'', v', u', hr', w912989, w997305, hQ'⟩ :=
      w622990 𝒢 a' b k (w353121 b 10 * v490912 n b) X L₂ r J _ (-(J / k)) (ι ⊕ Fin m) β (Sum.elim f f') v u hk
        (hka.trans w988971) w518161 (Nat.le_mul_of_pos_right _ w155656) w442415 w285371 w736210
        (w594740 w952475 f f' v u hQ) hΛ (by rwa [neg_neg])
    have w695531 : 𝒢'.w262278 b X' L' (v490912 n b * L') J :=
      w254837 w064394 w912989 w912989.1 w912989.2.1 w912989.2.2.1 (Nat.mul_le_mul_right _ w934791)
    exact ih 𝒢' b k X' L' r' J (Fin m') (Fin b') f'' v' u' (by omega) hk (hka.trans (w988971.trans w339526))
      w695531 w997305 (w764538 (w032824 hrn w513829) hQ')
  ·
    rw [← hL₂] at hAlg
    have w546006 : 𝒢.w262278 S X L₂ (w353121 S 11 * L₂) J := by
      refine w254837 w064394 w390116 (hs.trans (w988971.trans w547128)) w002215 w560155 ?_
      calc w353121 S 11 * L₂ ≤ c ^ 11 * (c ^ 8 * L) := Nat.mul_le_mul (le_of_eq (w128125 11)) w921561
        _ = c ^ 19 * L := by rw [← mul_assoc, ← pow_add]
        _ ≤ (c ^ 13) ^ 2 * L := by
          rw [← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc1 (by norm_num))
        _ ≤ (c ^ 13 * v490912 n b) ^ 2 * L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.le_mul_of_pos_right _ w155656) 2)
        _ ≤ _ := w780414 2 (by omega)
    exact w350877 𝒢 a' S k X L₂ r J ι β f v u hk (hka.trans w988971) hsym w546006
      (w604569 (L₂ := L₂) w064394 w988971 (by omega) hX w513829 w723562) hAlg
      (w764538 (w318179 (n + 1) k w513829) hQ)

end w439130.V.w121505
