import P.M61888
import P.M28137
import P.M44118
import P.M19582
import P.M14500

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

variable [v074912]

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem w238566 (p : ℕ) [Fact p.Prime] (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n) (j : ℕ) :
    null p (w080701.w702044 p) n k r τ γ U (j + 1) = null p (w080701.w702044 p) n k r τ γ U j ⊔ w707803 p n k r τ γ U j :=
  rfl

theorem w265788 (p : ℕ) [Fact p.Prime] (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n) (w : w300491 p ι (w080701.w702044 p)) :
    ∀ (j : ℕ) (F : v129527 (w080701.w702044 p) fun _ : ι => n), F ∈ null p (w080701.w702044 p) n k r τ γ U j →
      ev (w080701.w702044 p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ w707803 p n k r τ γ U i, ev (w080701.w702044 p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, w713276 => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (w713276 (by rw [h0, map_zero])).elim
  | j + 1, F, hF, w713276 => by
    rw [w238566] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases w055743 : ev (w080701.w702044 p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (w080701.w702044 p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact w713276 (by rw [map_add, h, w055743, add_zero])
      obtain ⟨i, hi, G, hG, w736210⟩ := w265788 p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, w736210⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, w055743⟩

theorem w500816 (p : ℕ) [Fact p.Prime] (y : w534253 ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : v129527 (w080701.w702044 p) fun _ : ι => n) :
    ev (w080701.w702044 p) (w198376 ι κ φ n s) (w664217 p (w080701.w702044 p) y) (v602423 (κ := κ) (φ := φ) (s := s) p n F) =
      ev (w080701.w702044 p) (fun _ : ι => n) (w664217 p (w080701.w702044 p) z) F := by
  unfold v602423 ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := w049429 (p := p) (S := w080701.w702044 p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact w711854.w763967.1 ht v.1.2 v.2

private theorem w718215 (hn : 0 < n) (l : w534253 ι κ φ s) : w198376 ι κ φ n s l ≤ n := by
  rcases l with m | c | w825404 | w874362 | u
  all_goals first | exact le_rfl | exact hn

end chain

section constants
private theorem w273044 (k s j : ℕ) : 0 ≤ w591178 k s j := by
  unfold w591178 w443216 w164545
  split_ifs
  · exact le_rfl
  · positivity

theorem w502218 (k : ℕ) : 0 ≤ w164545 k := by
  unfold w164545; positivity

theorem w285062 {k s : ℕ} (hθ : 0 < w864701 k s) (j : ℕ) : w864701 k s ≤ w762717 k s j := by
  unfold w762717
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem w047804 (k s j : ℕ) : w864701 k s ≤ w197929 k s j := by
  unfold w197929
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => w273044 k s i))
  unfold w443216; positivity

theorem w021271 {k s i j : ℕ} (hij : i ≤ j) : w769371 k s i ≤ w769371 k s j := by
  unfold w769371
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (w273044 k s 1) (w502218 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * w164545 k) := div_nonneg (sq_nonneg _) (by have := w502218 k; positivity)
  linarith

private theorem w156193 (k : ℕ) : (0 : ℝ) < v074912.sz k := by exact_mod_cast (show 0 < v074912.sz k by have := v074912.w641148 k; omega)
end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem w123221 (hs : 0 < s) : w591434 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) = Finset.univ := by
  ext l
  simp only [w591434, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | w825404 | w874362 | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := w874362.1.isLt; simp only; omega)
  · trivial


theorem w978341 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (v973332 (w198376 ι κ φ n s)) ≤ (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : v973332 (w198376 ι κ φ n s) ≃ Σ l, Fin (w198376 ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, w198376, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem w291665 {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : v129527 (w080701.w702044 p) dep) ∈ w722469 p dep (w080701.w702044 p) N := by
    rw [w516864]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [v957260] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem w938735 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type} [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : v129527 K dep} (hR : R ∈ w240864 p dep K 1 (θ * N)) :
    R ∈ w271546 p dep K (w502878 T) (μ * N) ∧ R ∈ w271546 p dep K 1 (μ * N) := by
  have w993775 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [w606670]
    intro a ha
    have h1 : v957260 p (w502878 T) a ≤ v957260 p 1 a :=
      w946431 (fun l => by unfold w502878; split_ifs <;> simp) a
    linarith [(w516864.1 hR) a ha]
  · rw [w606670]
    intro a ha
    linarith [(w516864.1 hR) a ha]
end count

section w171944
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem w908774 (p : ℕ) [Fact p.Prime] (hn : 0 < n) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ)
    (hc : w217070 p n y' (w491099 (s := s) (k := k) n z ρ u)) (i j : Fin s) (hij : i ≤ j) :
    ∀ l ∈ w591434 κ i, y' (.inr (.inl i)) l ≡ y' (.inr (.inl j)) l [ZMOD (p : ℤ) ^ w198376 ι κ φ n s l] := by
  intro l hl
  have key : w491099 (s := s) (k := k) n z ρ u (.inr (.inl i)) l = w491099 (s := s) (k := k) n z ρ u (.inr (.inl j)) l := by
    rcases l with m | c | w825404 | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [w591434, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [w491099, hl, le_trans hl hij]
    · rfl
  have h := (hc (.inr (.inl i)) l).trans (key ▸ (hc (.inr (.inl j)) l).symm)
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (w718215 hn l)) h

theorem w064530 : w839217 := by
  intro h1 w310858 h1f h2 w004267 w754179 ι κ φ _ _ _ n s k hι hκ hφ w143865 hnk w859586 z ρ u g τ γ x p _ N y' dp dq hρ hu hp hN
    w360284 hcong w350140 w328243 w374840 w604799 F hF
  by_contra w713276
  obtain ⟨i, hi, G, hG, w736210⟩ := w265788 p _ τ γ _ _ s F hF w713276
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := w859586.le
  have hθ := w859586.pos
  have w560657 := w859586.count
  have w442179 : (4 * k ^ 2 + 2 * k + 1) * k ≤ v074912.sz k := by
    have := v074912.w641148 k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have w128625 : 0 < N := lt_of_lt_of_le (w156193 k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have w935669 : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  have w822322 := w004267 ι κ φ n s k hι hκ hφ w143865 hnk w859586 z ρ u g τ γ x p N y' w604799 (fun c => (hρ c).1) hu hp hN w360284
    hcong i' (fun _ => G) (fun _ => hG)
  have w000881 : ev (w080701.w702044 p) (w198376 ι κ φ n s) (w664217 p (w080701.w702044 p) (y' (.inr (.inl L))))
      (∏ _a : Fin (w922812 k s (i' + 1) N), v602423 (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [w500816 p (y' (.inr (.inl L))) z (fun m => hcong (.inr (.inl L)) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ w736210
  have hE := w310858 p (w198376 ι κ φ n s) N y' (.inr (.inl L)) (w864701 k s) (w120647 κ n x i')
    (∏ _a : Fin (w922812 k s (i' + 1) N), v602423 (κ := κ) (φ := φ) (s := s) p n G) w000881 hθ
    (fun R hR => w822322 R
      (w938735 p _ (w591434 (ι := ι) (φ := φ) κ i') w128625.le (w285062 hθ _) hR).1
      (w938735 p _ (w591434 (ι := ι) (φ := φ) κ i') w128625.le (w047804 k s _) hR).2)
  have hL : (w689164.atom (w667447.t (.inr (.inl L)) Finset.univ (w864701 k s)) :
      w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)))) = w922546 κ n L := by
    simp only [w922546, L, w123221 hs]
  rw [hL] at hE
  have w240611 := w754179 h1 h1f h2 ι κ φ n s k hι hκ hφ w143865 hnk w859586 z ρ u x p N y' dp dq hρ hu hp hN w360284 hcong
    w350140 w328243 w374840 i'
  have w088162 : w465421 p (w198376 ι κ φ n s) N y' (w922546 κ n i') ≤ w465421 p (w198376 ι κ φ n s) N y' (w922546 κ n L) := by
    have hsub : w591434 (ι := ι) (φ := φ) κ i' ⊆ w591434 (ι := ι) (φ := φ) κ L := by
      rw [show w591434 (ι := ι) (φ := φ) κ L = Finset.univ from w123221 hs]; exact Finset.subset_univ _
    have w055063 := h1f p (w198376 ι κ φ n s) (y' (.inr (.inl i'))) (y' (.inr (.inl L))) (w591434 (ι := ι) (φ := φ) κ i') (w591434 (ι := ι) (φ := φ) κ L)
      (w864701 k s * N) (w908774 p w143865 z ρ u y' hcong i' L w935669) hsub
    exact fun Q hQ => w055063 hQ
  have w821773 := h1 p (w198376 ι κ φ n s) N y' (w922546 κ n L) (w922546 κ n i') (w120647 κ n x i')
  have w579418 := w821773.2.2.2.2.1 w088162
  have w631905 := w821773.2.2.2.2.2.1
  have hcard := w978341 (ι := ι) (κ := κ) (φ := φ) hι hκ hφ hnk hsk
  have hb : (Fintype.card (v973332 (w198376 ι κ φ n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans w442179)).trans hN
  have hR := w250562 (p := p) (dep := w198376 ι κ φ n s) (K := w080701.w702044 p) hθ w128625 hb
  have hD := w291665 p (w198376 ι κ φ n s) w128625
  have w800715 : (w864701 k s / 2) ^ Fintype.card (v973332 (w198376 ι κ φ n s)) ≤
      (Module.finrank (w080701.w702044 p) (w240864 p (w198376 ι κ φ n s) (w080701.w702044 p) 1 (w864701 k s * N)) : ℝ) /
        Module.finrank (w080701.w702044 p) (w461399 p (w198376 ι κ φ n s) (w080701.w702044 p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have w294697 : w769371 k s (i' : ℕ) / (v074912.sz k : ℝ) ≤ w769371 k s s / (v074912.sz k : ℝ) :=
    div_le_div_of_nonneg_right (w021271 (by simp only [i']; omega)) (w156193 k).le
  linarith
end w171944

end w439130.w949381.w391179
