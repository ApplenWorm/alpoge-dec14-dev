module
public import P.M48614
public import P.M34892

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module
open w439130.v896959 (w168457 w627752)
open Fintype (card)

private theorem w421693 (F : Type) [Field F] [NumberField F] : 1 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [w627752]
  linarith

private theorem w779849 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ w168457 x :=
  Real.log_nonneg (le_max_left _ _)

private theorem w047811 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    v023688 (Algebra.norm ℤ x) ≤ finrank ℚ F * w168457 x := by
  set h := max 1 (house (x : F))
  have h1 : 1 ≤ h := le_max_left _ _
  have hw : ∀ w : InfinitePlace F, w (x : F) ≤ h := fun w => by
    rw [← w.norm_embedding_eq]
    exact (norm_embedding_le_house _ _).trans (le_max_right _ _)
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F := by
    have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [e, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (by positivity) _)
      fun w _ => pow_le_pow_left₀ (by positivity) (hw w) _
  have hmax : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F :=
    max_le (one_le_pow₀ h1) hN
  calc v023688 (Algebra.norm ℤ x) ≤ Real.log (h ^ finrank ℚ F) :=
        Real.log_le_log (by positivity) hmax
    _ = finrank ℚ F * w168457 x := by rw [Real.log_pow]; rfl

private theorem w217813 {G : ℕ → ℕ} (hG : w767388 G) {b d k : ℕ} (hb : 2 ≤ b) (hd : d ≤ b)
    (hk : k ≤ b) : 5 * k * (d + 1) * b ≤ G b := by
  have h4 : (b + 2) ^ 4 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : 5 * k * (d + 1) * b ≤ (b + 2) ^ 4 := by
    have h1 : 5 * k * (d + 1) * b ≤ 5 * b * (b + 1) * b := by gcongr
    have e1 : 5 * b * (b + 1) * b = 5 * b ^ 3 + 5 * b ^ 2 := by ring
    have e2 : (b + 2) ^ 4 = b ^ 4 + 8 * b ^ 3 + 24 * b ^ 2 + 32 * b + 16 := by ring
    omega
  exact hp.trans (h4.trans (hG.2 b))

private theorem w497114 {G : ℕ → ℕ} (hG : w767388 G) {b K : ℕ} (hK : K ≤ G b) :
    G K + 1 ≤ G^[99] b := by
  have hlt : ∀ x, x < G x := fun x => (Nat.lt_succ_self x).trans_le
    ((Nat.le_add_right _ 1).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 x)))
  have w759487 : id ≤ G := fun x => (hlt x).le
  calc G K + 1 ≤ G (G K) := hlt _
    _ ≤ G^[3] b := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      exact hG.1 (hG.1 hK)
    _ ≤ G^[96] (G^[3] b) := Function.id_le_iterate_of_id_le w759487 96 _
    _ = G^[99] b := (Function.iterate_add_apply G 96 3 b).symm

theorem w439930 : w791717 := by
  intro G G' hL w560534 d ι κ _ _ n s k hn hk
  set b := d + card ι + card κ + n + s + k with w749989
  set c := 5 * k * (d + 1) with w215133
  have hc : 0 < c := by positivity
  have w777486 : k ≤ b := by omega
  have hK : c * b ≤ G b := w217813 hL.1 (by omega) (by omega) w777486
  have hcb : ∀ x, x ≤ b → x ≤ c * b := fun x hx => hx.trans (Nat.le_mul_of_pos_left b hc)
  have w966832 : k ≤ c * b := hcb k w777486
  have hC := w560534 d ι κ n s (c * b) (hcb _ (by omega)) (hcb _ (by omega)) (hcb _ (by omega)) hn
    (hcb _ (by omega)) (hcb _ (by omega))
  set Q : ℝ := (G (c * b) : ℝ)
  have w307765 : 0 ≤ Q := Nat.cast_nonneg _
  have hQ : 0 < Q + 1 := by positivity
  refine ⟨1 / (Q + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    have h : ((G (c * b) : ℕ) : ℝ) + 1 ≤ G' b := by
      exact_mod_cast (w497114 hL.1 hK).trans (hL.2 b)
    exact h
  intro F _ _ hd J z r u g τ γ M w970660 hz hr hg hM w354958
  have scale : ∀ x : ℝ, x ≤ 1 / (Q + 1) * J → (Q + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  have hD1 := w421693 F
  have w227209 := scale _ w970660
  have hJ1 : Q + 1 ≤ J := by nlinarith
  have w632629 : 0 < J := by linarith
  have w578897 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [w215133]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w303204 : J ≤ c * J := by nlinarith
  have w051119 : (k : ℝ) ≤ b := by exact_mod_cast w777486
  have w205450 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  obtain ⟨p, hp, σ, w729626, hkp, hnorm, hG⟩ :=
    hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by linarith)
    (by
      have : Q * w627752 F ≤ (Q + 1) * w627752 F := by nlinarith
      have e : w627752 F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans w966832, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 := w779849 ((r i).coeff a)
      have h2 : Q * w168457 ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans w303204)
    (fun j hj => by
      obtain ⟨hg1, w528902, hγ⟩ := hg j hj
      have hn1 : v023688 (Algebra.norm ℤ (z (u j))) ≤ d * w168457 (z (u j)) := by
        have := w047811 (z (u j))
        rwa [hd] at this
      have w922698 : w168457 (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans w966832, ?_, div_nonneg w528902 hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left w922698 w579870]
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (v023688 (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (v023688 (Algebra.norm ℤ (z (u j))) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [w205450]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left w051119 hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [w205450]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) w303204 w632629.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, w729626, lt_of_le_of_lt w966832 hkp, hnorm, fun Q hQ' =>
    hG Q (w439130.w966260.Core.w744572 p _ n w966832 hcpos _ _ γ _ s hQ')⟩

end w439130.V.w618655.v477383
