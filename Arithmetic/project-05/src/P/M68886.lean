import P.M42243

noncomputable section
namespace w439130.v861911.v633830
open NumberField Height MvPolynomial Module w313156

namespace w581106

theorem w441119 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem w170640 {ι τ F : Type} [Fintype ι] [Field F] [NumberField F] (ρ : ι → MvPolynomial τ F) :
    0 ≤ w913095 ρ :=
  logHeight_nonneg _

theorem w730452 {τ : Type} {P : τ → Prop} (s : Fin 1 ≃ {t : τ // ¬ P t}) (t : τ) :
    P t ↔ t ≠ (s 0).1 := by
  constructor
  · intro h he
    exact (s 0).2 (he ▸ h)
  · intro h
    by_contra hP
    apply h
    have he := s.apply_symm_apply ⟨t, hP⟩
    rw [Subsingleton.elim (s.symm ⟨t, hP⟩) 0] at he
    exact (congrArg Subtype.val he).symm

theorem w511234 {k U q a b hc hz P L bN bL cN w809109 : ℝ} (hc0 : 0 ≤ hc) (w333658 : 0 ≤ hz) (hL : 0 ≤ L)
    (hk : k ≤ U) (w350689 : a ≤ 1) (hab : a ≤ b) (hB : bN ≤ bL) (hC : cN ≤ w809109) :
    k * hc + (q + 1) * hz + a * (hc + hz) + P + bN * L + cN ≤
      (q + 1 + b) * hz + (U + 1) * hc + P + bL * L + w809109 := by
  have h1 : k * hc ≤ U * hc := mul_le_mul_of_nonneg_right hk hc0
  have h2 : a * hc ≤ hc := mul_le_of_le_one_left hc0 w350689
  have h3 : a * hz ≤ b * hz := mul_le_mul_of_nonneg_right hab w333658
  have h4 : bN * L ≤ bL * L := mul_le_mul_of_nonneg_right hB hL
  linarith

end w581106

open w581106 in
theorem w772074 : w581106 := by
  intro hDE w149565 w707638 w630093 w668883 hUS w673609 w689696 w875129 w045178 w247499 w463283 w045661 𝒟 e B C w297803 n ι τ F _ _ _ _ Λ ρ z w795580 w216390 hι hτ hhom hΛ w579418
  classical
  obtain ⟨w807791, w740289⟩ := hUS n ι τ F ρ hι hτ hhom
  obtain ⟨j, S, w291150, hmax⟩ := w247499 _ F Sum.isLeft (Sum.elim (w029893 ρ) z) e (w297667 n)
  obtain ⟨v, w573381⟩ := hDE _ F _ _ _ S
  have w328980 : j ≤ w297667 n := w291150 ▸ S.D.card_le_univ.trans w807791
  have w681299 : w297667 n ≤ w892801 e (w297667 n) j := w045178.1 _ _ _
  have w876005 : ∀ i, aeval (Sum.elim (w029893 ρ) z) (w960936 ρ i) = 0 := fun i =>
    (w673609 ι τ F ρ z 0 i).1.trans (w579418 i)
  obtain ⟨htan, w116864⟩ := w463283 _ F Sum.isLeft _ e (w297667 n) j S v ι (w960936 ρ) w573381 w291150 hmax w740289 w876005
  have w685657 := (w707638 w045661 𝒟 e B C w297803 _ F Sum.isLeft (Sum.elim (w029893 ρ) z) _ S v (Sum.inr '' Λ) w573381
    (w216390.imp_right fun h => by rw [h, Set.image_empty]) (w807791.trans w681299) w795580
    (by rintro _ ⟨t, ht, rfl⟩; exact hΛ t ht)).resolve_left w116864
  by_cases hz : z = 0
  · left
    rw [hz, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (w170640 ρ) (Nat.cast_nonneg _))
  obtain ⟨q, s, hs0, hind, w477261⟩ := w630093 w149565 _ τ F (w029893 ρ) z _ S v Λ w573381 hz
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · left
    have hiso := w668883 _ τ F (w029893 ρ) z _ S (s 0) (w807791.trans w681299) hs0 (fun t => w730452 s t)
    refine hiso.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (w170640 ρ) (Nat.cast_nonneg _)))
    exact_mod_cast w045178.2.2.1 _ _ (w045178.2.1 e _ j _ w328980)
  · right
    refine ⟨q, fun k => v (.inr (s k.succ)) ∘ .inr, hq, ?_, hind, ?_⟩
    · intro k i
      have w559697 : Sum.inr (s k.succ).1 ∉ S.D := (s k.succ).2
      have w363338 := (w149565 _ F Sum.isLeft _ _ S v w573381).1 _ w559697 rfl
      have h := (w673609 ι τ F ρ z (v (.inr (s k.succ))) i).2 (fun k' => w363338 _ rfl)
      rw [htan _ w559697 rfl i] at h
      exact h.symm
    · have w596599 := w875129 _ τ F (w029893 ρ) z S.D q s
      obtain ⟨h1, h2, h3⟩ := w689696 _ τ F (w029893 ρ) z Λ
      rw [Fintype.sum_bool, h1, h2, h3] at w685657
      refine w477261.trans (w685657.trans ?_)
      have hκ : (Fintype.card (Σ i, (ρ i).support) : ℝ) ≤ w297667 n := by
        rw [Fintype.card_sum] at w807791
        exact_mod_cast (Nat.le_add_right _ _).trans w807791
      have hnN : (n : ℝ) ≤ w892801 e (w297667 n) j := by
        exact_mod_cast (Nat.le_add_right n 3).trans ((w045178.2.2.2.2 n).trans w681299)
      have hab : (1 / (w892801 e (w297667 n) j + 1) : ℝ) ≤ 1 / (n + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have w350689 : (1 / (w892801 e (w297667 n) j + 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg (w892801 e (w297667 n) j) : (0 : ℝ) ≤ _)]
      have hB : (B (w892801 e (w297667 n) j) (finrank ℚ F) : ℝ) ≤ lift e B n (finrank ℚ F) := by
        exact_mod_cast w045178.2.2.2.1 e B n _ j w328980
      have hC : (C (w892801 e (w297667 n) j) (finrank ℚ F) : ℝ) ≤ lift e C n (finrank ℚ F) := by
        exact_mod_cast w045178.2.2.2.1 e C n _ j w328980
      have key := w511234 (q := q) (P := w743146 (fun _ => ()) Λ z) (logHeight_nonneg (w029893 ρ))
        (logHeight_nonneg z) (w441119 F) hκ w350689 hab hB hC
      have hc : logHeight (w029893 ρ) = w913095 ρ := rfl
      rw [hc] at key w596599 ⊢
      linarith

end w439130.v861911.v633830
