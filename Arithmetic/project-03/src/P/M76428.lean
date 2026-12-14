module
public import P.M38007

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V.w618655 w439130.V.w564828
open Fintype (card)

private theorem w583498 (n : ℕ) : 4 * n ^ 2 ≤ 2 ^ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h : 2 ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
      have h1 : n + 1 ≤ 2 * n ^ 2 := by nlinarith
      rw [h]
      calc 4 * (n + 1) ^ 2 ≤ 4 * (2 * n ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
        _ ≤ (4 * n ^ 2) ^ 2 := by nlinarith
        _ ≤ (2 ^ 2 ^ n) ^ 2 := Nat.pow_le_pow_left ih 2

private theorem w504879 {a b k l : ℕ} (hab : a ≤ b) (w794563 : k ≤ l) : w353121 a k ≤ w353121 b l :=
  calc (1000 * (a + 1)) ^ k ≤ (1000 * (b + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (1000 * (b + 1)) ^ l := Nat.pow_le_pow_right (by omega) w794563

private theorem w216371 (a k : ℕ) : 0 < w353121 a k := by
  unfold w353121
  exact pow_pos (by omega) k

private theorem w974999 {a k : ℕ} (hk : 0 < k) : a ≤ w353121 a k :=
  calc a ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ k := Nat.le_self_pow hk.ne' _

private theorem w988879 {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : c ≤ t) :
    (s + 2) ^ 2 * t + 2 * t ≤ (s + 4) ^ 2 * t - c := by
  nlinarith [mul_nonneg hs ht]

private theorem w222974 {𝒢 : Germ ℚ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ}
    {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} {G G' : ℝ} (h : G' ≤ G)
    (hG : 𝒢.w979768 f v u G) : 𝒢.w979768 f v u G' := by
  unfold Germ.w979768 w950587 at *
  obtain ⟨o, ho, hle, hb⟩ := hG
  exact ⟨o, ho, h.trans hle, hb⟩

theorem w482939 : w714467 := by
  intro w952475 w756604 w064394 w976806 w622990 w279302 𝒢 s a k X L J ι _ f hs hk hka w390116 w397415 w418712
  obtain ⟨hM, -⟩ := w976806
  have hsa : 𝒢.s ≤ a := w390116.1
  have w073567 : a ≤ L := w390116.2.1
  have hL : 0 < L := w390116.2.2.1
  have hX : 2 ≤ X := w390116.2.2.2.1
  have w451657 : a ≤ up s a := (hM s s a a le_rfl le_rfl).1
  have w572776 : up s a ≤ up s (up s a) := (hM s s (up s a) (up s a) le_rfl le_rfl).1
  have w221586 : up s (up s a) ≤ w314825 s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.1
  have w382561 : w314825 s (up s (up s a)) ≤ w314825 s (up s (up s a)) ^ 4 :=
    Nat.le_self_pow (by norm_num) _
  have w883302 : 0 < v490912 s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.2.2.1
  have w686853 : v490912 s (up s a) ≤ v490912 s (up s (up s a)) := (hM s s _ _ le_rfl w572776).2.2.2.2.2
  have w537303 : up 𝒢.s a ≤ up s a := (hM 𝒢.s s a a hs le_rfl).2.1
  have w128125 : w353121 (up s a) 10 ≤ w353121 (w314825 s (up s (up s a)) ^ 4) 13 :=
    w504879 (w572776.trans (w221586.trans w382561)) (by norm_num)
  have w761377 : v490912 (s + 1) a =
      (w353121 (w314825 s (up s (up s a)) ^ 4) 13 * v490912 s (up s (up s a))) ^ (2 * s + 6) := by
    rw [v490912]
  have hcpos : 0 < w353121 (w314825 s (up s (up s a)) ^ 4) 13 := w216371 _ _
  have w552572 : w353121 (up s a) 10 ≤ w353121 (w314825 s (up s (up s a)) ^ 4) 13 * v490912 s (up s (up s a)) :=
    calc w353121 (up s a) 10 ≤ w353121 (w314825 s (up s (up s a)) ^ 4) 13 := w128125
      _ ≤ w353121 (w314825 s (up s (up s a)) ^ 4) 13 * v490912 s (up s (up s a)) := Nat.le_mul_of_pos_right _ w883302
  have w660026 : v490912 s (up s a) ≤ w353121 (w314825 s (up s (up s a)) ^ 4) 13 * v490912 s (up s (up s a)) :=
    calc v490912 s (up s a) ≤ v490912 s (up s (up s a)) := w686853
      _ ≤ w353121 (w314825 s (up s (up s a)) ^ 4) 13 * v490912 s (up s (up s a)) := Nat.le_mul_of_pos_left _ hcpos
  have hA1 : 0 < w353121 (w314825 s (up s (up s a)) ^ 4) 13 * v490912 s (up s (up s a)) := Nat.mul_pos hcpos w883302
  generalize hA : w353121 (w314825 s (up s (up s a)) ^ 4) 13 * v490912 s (up s (up s a)) = A at w761377 w552572 w660026 hA1
  have w772803 : up s a ≤ A := (w974999 (by norm_num)).trans w552572
  have hL₁ : L ≤ A ^ 3 * L := Nat.le_mul_of_pos_left _ (pow_pos hA1 3)
  have w468880 : up s a ≤ A ^ 3 * L :=
    w772803.trans ((Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ hL))
  have w484301 : 𝒢.w262278 a X L (v490912 (s + 1) a * L) J := w390116
  have w662240 := (w064394 ℚ 𝒢 a X L).2.2.2.2.2.2 _ J w484301
  have w233991 : 𝒢.w262278 (up s a) X (A ^ 3 * L) (A ^ (2 * 𝒢.s + 3) * (A ^ 3 * L)) J := by
    refine (w662240.2 (up s a) (A ^ 3 * L) _ (hsa.trans w451657) w468880 (Nat.mul_pos (pow_pos hA1 3) hL)).1 ?_
    rw [w761377, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have w477261 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range 𝒢.D) := by
    intro d
    rw [(w064394 ℚ 𝒢 a X L).2.2.1 d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have w736018 := (w064394 ℚ 𝒢 a X (A ^ 3 * L)).2.1 hX
  have w813786 : 𝒢.w972198 a X (A ^ 3 * L) J f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) := by
    refine ⟨⟨⟨w397415.1.1, fun l => ⟨(w064394 ℚ 𝒢 a X L).1 X _ (f l) (by omega) le_rfl hL₁ (w397415.1.2 l).1,
      (w397415.1.2 l).2⟩⟩, w397415.2⟩, w418712, ⟨⟨?_, ?_⟩, by simp⟩, fun v _ h _ => w477261 _⟩
    · have he : (Sum.elim 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K)) =
          𝒢.D ∘ Equiv.sumEmpty (Fin 𝒢.s) Empty := by
        funext x; rcases x with x | x
        · rfl
        · exact x.elim
      rw [he]
      exact w736018.1.1.comp _ (Equiv.injective _)
    · rintro (x | x) i
      · exact w736018.1.2 x i
      · exact x.elim
  have hQ : 𝒢.w979768 f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 0 := by
    have hrows : 𝒢.w581994 (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) f = w217348 ι := Matrix.ext fun e _ => e.elim
    unfold Germ.w979768
    rw [hrows]
    exact (w952475.2 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.w581994 𝒢.D f) 0).1.mpr le_rfl
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have w531709 := w662240.1
  have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
  have w632629 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) w531709
  have w462571 : 4 * a ^ 2 ≤ 2 ^ size (v490912 (s + 1) a * L) := by
    have w745002 : 0 < v490912 (s + 1) a := (hM (s + 1) (s + 1) a a le_rfl le_rfl).2.2.2.2.1
    have w410137 : a ≤ v490912 (s + 1) a * L := w073567.trans (Nat.le_mul_of_pos_left _ w745002)
    have h2 : a ≤ 2 ^ (v490912 (s + 1) a * L) := w410137.trans (Nat.lt_two_pow_self).le
    unfold size
    exact (w583498 a).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))
  have w101032 : Real.log 12 ≤ 4 * Real.log 2 := by
    calc Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have w345303 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have w463900 : (𝒢.s : ℝ) * Real.log 12 ≤ J / k := by
    rw [le_div_iff₀ w306636]
    calc (𝒢.s : ℝ) * Real.log 12 * k = ((𝒢.s * k : ℕ) : ℝ) * Real.log 12 := by push_cast; ring
      _ ≤ ((a * a : ℕ) : ℝ) * (4 * Real.log 2) :=
          mul_le_mul (by exact_mod_cast Nat.mul_le_mul hsa hka) w101032 (Real.log_nonneg (by norm_num))
            (Nat.cast_nonneg _)
      _ = ((4 * a ^ 2 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      _ ≤ ((2 ^ size (v490912 (s + 1) a * L) : ℕ) : ℝ) * Real.log X :=
          mul_le_mul (by exact_mod_cast w462571) w345303 (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ J := w531709
  set Λ : ℝ := (s + 4) ^ 2 * J / k - 𝒢.s * Real.log 12 with w629838
  have w846707 : 0 ≤ J / k := div_nonneg w632629 w306636.le
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hΛ : ((s : ℝ) + 2) ^ 2 * J / k + 2 * J / k ≤ Λ := by
    rw [w629838, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    exact w988879 hs0 w846707 w463900
  have w437587 : 0 ≤ Λ := by
    have h1 : 0 ≤ ((s : ℝ) + 2) ^ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (sq_nonneg _) w846707
    have h2 : 0 ≤ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (by norm_num) w846707
    linarith only [h1, h2, hΛ]
  have w905757 : -J ≤ Λ := by linarith only [w437587, w632629]
  rcases w756604 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.w581994 𝒢.D f) (Real.exp (-Λ)) (fun l => (w397415.1.2 l).2) w418712
    (Real.exp_pos _) with w045178 | hSB
  · exfalso
    obtain ⟨𝒢', X', L', n, r', b, f', v', u', hr', w912989, w997305, w250590⟩ :=
      w622990 𝒢 a (up s a) k A X (A ^ 3 * L) 𝒢.s J 0 Λ ι Empty f 𝒢.D _ hk hka w537303 w552572 w233991 w813786 le_rfl hQ
        w905757 w045178
    have hr1 : (1 : ℝ) ≤ 𝒢.s := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r') hr')
    have hs' : 𝒢'.s ≤ up s a := w912989.1
    have w002387 : up s a ≤ L' := w912989.2.1
    have hL' : 0 < L' := w912989.2.2.1
    have w695531 : 𝒢'.w262278 (up s a) X' L' (v490912 s (up s a) * L') J :=
      (((w064394 ℚ 𝒢' (up s a) X' L').2.2.2.2.2.2 _ J w912989).2 (up s a) L' _ hs' w002387 hL').1
        (Nat.mul_le_mul_right _ w660026)
    refine w279302 s 𝒢' (up s a) k X' L' r' J (Fin n) (Fin b) f' v' u' (hr'.trans_le hs) hk (hka.trans w451657) w695531
      w997305 (w222974 ?_ w250590)
    rw [min_eq_left (le_mul_of_one_le_left w437587 hr1)]
    linarith only [hΛ]
  · convert hSB using 1
    rw [Fintype.card_fin, Real.exp_neg, div_inv_eq_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 12),
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [w629838]
    ring

end w439130.V.w121505
