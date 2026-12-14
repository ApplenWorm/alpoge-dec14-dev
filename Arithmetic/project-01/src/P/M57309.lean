import P.M89658
import P.M40766
import P.M77512

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

variable {A : v166225} {n : ℕ} {L : w140411 A n}

private theorem w738851 (h : L.v502187) : (2 : ℝ) ≤ L.U := by
  have w715732 : (100 : ℝ) ≤ L.U := by exact_mod_cast h.w883062.1
  linarith

private theorem w911372 (h : L.v502187) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (w738851 h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (w738851 h)) hk.ne')

private theorem v523752 (h : L.v502187) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (w738851 h))

private theorem w582702 (h : L.v502187) : (1 : ℝ) ≤ L.S.lam := (v523752 h 30).trans h.lam.1

private theorem w010460 (h : L.v502187) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1

private theorem w312673 (h : L.v502187) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (w010460 h)) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem w058989 (h : L.v502187) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (w010460 h)

private theorem w738150 (h : L.v502187) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (w010460 h)) (v523752 h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (w312673 h) (Nat.cast_nonneg _)
    _ = L.top := by rw [w140411.top]; ring

private theorem w421328 (h : L.v502187) {y : A.M.F} {E : ℝ} (hy : A.v011500 L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.w135607 y := by
  obtain ⟨fin, w501155, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.w392597 :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.w883062.1]) 15)).trans h.low.1
  have w866059 : 2 * L.top ≤ L.S.w806956 :=
    (mul_le_mul_of_nonneg_right (w911372 h (by norm_num : 0 < 16)) (w058989 h)).trans
      h.low.2.1
  exact ⟨fin, w904492.w327685.mono w501155 hρ, hD.trans (hE.trans w866059)⟩

private theorem w672514 (h : L.v502187) : L.S.w894435 ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (w312673 h)
  have hR : (1 : ℝ) ≤ L.S.w392597 := by exact_mod_cast L.S.one_le
  have w015004 : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [w738851 h]) 3
  have hsq : (L.S.w392597 : ℝ) ^ 2 ≤ (L.S.w392597 : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have w498488 : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := w911372 h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this w015004.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.w392597 : ℝ) ^ 3 := by positivity
  have w513829 : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (w010460 h) (one_le_pow₀ (w582702 h))
  rw [w140411.h, le_div_iff₀ w015004, v501792.w894435]
  calc 2 * L.S.c₀ * (L.S.w392597 : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3) := mul_le_mul_of_nonneg_right w498488 hc₀
    _ ≤ L.J := h.w194281
    _ ≤ _ := w513829

private theorem w345936 (h : L.v502187) : L.S.v159054 ≤ L.ε / 2 := by
  have w072795 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [w738851 h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [w140411.ε, le_div_iff₀ w072795]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (w911372 h (by norm_num)) w072795.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]

private theorem w865472 (h : L.v502187) (h0 : 0 ≤ L.S.w456622) : L.S.w456622 ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (v523752 h 15)).trans h.w456622.1

private theorem w596169 (h : L.v502187) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.w794754 - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.w794754 - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.w794754 - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.w794754 - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (w911372 h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.w987722.2.2.1

private theorem w228044 (h : L.v502187) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (w596169 h hk)
  have : 0 ≤ (n : ℝ) * L.S.w794754 := mul_nonneg (Nat.cast_nonneg _) h.w987722.2.2.2.1
  linarith

theorem w891011 : w919908 := by
  intro w411657 transfer w475736 w499570 finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z w512847
  have K := w411657 L.S
  have w786556 : w931289 (Z ∘ Sum.inl) z 0 := w439130.E.w730737.1 Z _ 0 w512847 .inl
  have w637451 : w931289 (Z ∘ Sum.inr) z' 0 := w439130.E.w730737.1 Z _ 0 w512847 .inr
  obtain ⟨y₁, obj₁, w982366⟩ := lift _ w786556
  obtain ⟨y₂, obj₂, w777263⟩ := lift' _ w637451
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.w361913
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.w361913
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.w361913
  have ht := ok.ht
  have w460537 : L.S.w135607 y₁ := w421328 hL obj₁ (by linarith [w738150 hL hc₁])
  have w738821 : L.S.w135607 y₂ := w421328 hL obj₂ (by linarith [w738150 hL hc₂])
  obtain ⟨w335265, w734449, w620629⟩ := transfer L.S y₁ y₂ w460537 w738821
  have rep : L.S.w710721 Z (w286084 w w') (w272303 a a') (y₁ ⊞₂ y₂)
      (c * L.ε + c' * L.ε + L.S.v159054) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.w456622) := by
    refine K.mono (K.and (K.and w982366 w777263) w620629) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := w499570 L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => w512847.1 _) (fun α => w512847.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, w305471⟩ := r
    refine ⟨fr, fun E hE => w305471 E ?_⟩
    obtain ⟨u, w855738⟩ := hE
    exact ⟨u, w855738.trans (by linarith [hL.w987722.1])⟩
  have w002935 : L.S.w889322 Z L.π := by
    intro P hP
    obtain ⟨E, u, w855738⟩ := (w475736 Z _ L.x w512847).1 L.S ok.w641148 P hP
    exact ⟨E, u, w855738.trans (w596169 hL ok.card)⟩
  obtain ⟨g, hg⟩ := (w475736 Z _ L.x w512847).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : v987712 (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [v987712]
  rw [e] at hg
  have off : w932892 (w060389 g (v987712 id Z)) Z L.π := le_trans hg (w228044 hL ok.card)
  have w348618 : A.D (y₁ ⊞₂ y₂) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [w672514 hL]
  obtain ⟨w342715, -, -⟩ := obj₁
  obtain ⟨w217880, -, -⟩ := obj₂
  obtain ⟨y, w926196, w099973⟩ := finish L hL Z Z id (w286084 w w') (w286084 w w')
    (w272303 a a') (y₁ ⊞₂ y₂) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.v159054) (c * L.μ₁ + c' * L.μ₁ + L.S.w456622)
    one_pos (w342715.box w217880) w348618 (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) w002935 w512847.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, w926196, K.mono w099973 (by push_cast; linarith [w865472 hL w734449]) fun P _ hq => ?_⟩
  obtain ⟨fr, w305471⟩ := hq
  exact ⟨fr, fun E hE => (w305471 E hE).trans (by push_cast; linarith [w345936 hL])⟩

end w439130.w906888.w682013.v992012
