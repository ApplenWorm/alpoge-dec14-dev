module
public import P.M37875
import P.M56539
import P.M81807
import P.M79461
import P.M49694
import P.M22454

@[expose] public section

noncomputable section

namespace w920300.w403676.v774328.w175802.w426714

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w755722 (a : ℝ) (m : ℕ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  have h1 : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
  rw [← h1, Int.cast_le, Int.ceil_le]

theorem w795829 (a : ℝ) (m : ℤ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  rw [Int.cast_le, Int.ceil_le]

theorem w623538 (q : ℕ) (a : ℝ) :
    (w459726 (0 : M.F) q).step a = w264436 fun j : Fin q => if a ≤ ((j : ℕ) : ℝ) then ⊤ else ⊥ := by
  simp only [w459726, w768039, w023178.w120855, w560912.w328518, w560912.w767154, sub_nonpos]

theorem w639782 (q : ℕ) (a : ℝ) :
    (w459726 (0 : M.F) q).step a = (w459726 (0 : M.F) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [w623538, w623538]
  simp only [w755722 a]

theorem w356954 (κ : ℝ) (b w669257 : ℕ) (θ x : ℝ) :
    w763058 κ b w669257 θ x = (((b : ℤ) * ⌊(x / κ + w669257 + θ) / b⌋ : ℤ) : ℝ) := by
  unfold w763058
  push_cast
  ring

theorem w236970 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b w669257 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (w596062 c g hg hκ b w669257 θ q).step a = ⨆ t ∈ {t | a ≤ w763058 κ b w669257 θ t}, (c.step t).w324956 g q := by
  simp only [w596062, w560912.w900059, w569116.w324956, w023178.w120855]

theorem w436438 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b w669257 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (w596062 c g hg hκ b w669257 θ q).step a = (w596062 c g hg hκ b w669257 θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [w236970, w236970]
  simp only [Set.mem_setOf_eq, w356954, w795829 a]

end w920300.w403676.v774328.w175802.w426714

namespace w920300.w403676.v774328.w175802

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w023012 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b w669257 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (v387518 c g hg hκ b w669257 θ q).step a = (v387518 c g hg hκ b w669257 θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  w601811.w301377 (w426714.w639782 q) (w426714.w436438 c hg hκ b w669257 θ q) a

theorem w740253 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) {θ : ℝ} (hθ : 0 ≤ θ) (w511358 : θ < b)
    (htop : ∀ x ≤ -κ * ((w669257 : ℝ) - b), c.step x = w657597.const ⊤) {q n : ℕ} (hn : 2 * w669257 ≤ n) (hnq : n ≤ q) :
    w223023 q w669257 (n - 2 * w669257) (w408787 g w669257 b (fun i => c.step (κ * ((i : ℝ) - w669257 - θ)))) ≤
      (v387518 c g hg hκ b w669257 θ q).step (n : ℝ) := by
  have w336326 : κ ≠ 0 := hκ.ne'
  have w743982 : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ w763058 κ b w669257 θ t → (c.step t).w324956 g q ≤ (w596062 c g hg hκ b w669257 θ q).step x := by
    intro t x hx
    rw [w426714.w236970]
    exact le_iSup₂_of_le t hx le_rfl
  have w411142 : w763058 κ b w669257 θ (-κ * ((w669257 : ℝ) - b)) = b := by
    unfold w763058
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ w336326]
    have h2 : ⌊(-((w669257 : ℝ) - b) + w669257 + θ) / b⌋ = 1 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_one, le_div_iff₀ w743982]; linarith
      · rw [Int.cast_one, div_lt_iff₀ w743982]; linarith
    rw [h2]
    push_cast
    ring
  have w556693 : ∀ x : ℝ, x < 0 → (w596062 c g hg hκ b w669257 θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have h := hxi (-κ * ((w669257 : ℝ) - b)) x (by rw [w411142]; linarith)
    rwa [htop _ le_rfl, w042289.w494597 hg, w800802] at h
  have w378092 : ∀ i ∈ w897269 w669257 b, i ≤ 2 * w669257 ∧ w763058 κ b w669257 θ (κ * ((i : ℝ) - w669257 - θ)) = i := by
    intro i hi
    simp only [w897269, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, w053627⟩, rfl⟩ := hi
    refine ⟨?_, ?_⟩
    · calc k * b ≤ (2 * w669257 / b) * b := Nat.mul_le_mul_right _ w053627
        _ ≤ 2 * w669257 := Nat.div_mul_le_self _ _
    · unfold w763058
      rw [mul_div_cancel_left₀ _ w336326]
      have h3 : (((k * b : ℕ) : ℝ) - w669257 - θ + w669257 + θ) / b = (k : ℝ) := by
        rw [div_eq_iff w743982.ne']
        push_cast
        ring
      rw [h3, Int.floor_natCast]
      push_cast
      ring
  have hU : (w459726 (0 : M.F) q).step (n : ℝ) ≤ (v387518 c g hg hκ b w669257 θ q).step (n : ℝ) := by
    show _ ≤ (w459726 (0 : M.F) q ⊞₂ w596062 c g hg hκ b w669257 θ q).step (n : ℝ)
    rw [w560912.w823686]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [w556693 (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ w897269 w669257 b, ((c.step (κ * ((i : ℝ) - w669257 - θ))).w324956 g i).map
      (w165934 ((X : K[X]) ^ (n - i)) i q) ≤ (v387518 c g hg hκ b w669257 θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨w264240, hri⟩ := w378092 i hi
    have w660186 : i ≤ n := w264240.trans hn
    have w513829 := w194744.w516251 (c.step (κ * ((i : ℝ) - w669257 - θ))) hg w660186 hnq
    have hC := w164368.w926835 ((c.step (κ * ((i : ℝ) - w669257 - θ))).w324956 g i) (n - i) q
    have w899486 : (w459726 (0 : M.F) q).step (n : ℝ) ≤ (w459726 (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (w459726 (0 : M.F) q).anti (by push_cast [w660186]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - w669257 - θ))).w324956 g q ⊓ (w459726 (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (v387518 c g hg hκ b w669257 θ q).step (n : ℝ) := by
      show _ ≤ (w459726 (0 : M.F) q ⊞₂ w596062 c g hg hκ b w669257 θ q).step (n : ℝ)
      rw [w560912.w823686]
      refine le_iInf₂ fun c' hc' => le_iSup_of_le ((n - i : ℕ) : ℝ) ?_
      rw [inf_comm]
      refine inf_le_inf_left _ (hxi _ _ ?_)
      rw [hri]
      simp only [Set.mem_Iio] at hc'
      push_cast [w660186]
      linarith
    calc _ ≤ ((w459726 (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - w669257 - θ))).w324956 g q) ⊓
          (w459726 (0 : M.F) q).step ((n - i : ℕ) : ℝ) := le_inf (w513829.trans (le_of_eq (sup_comm _ _))) hC
      _ = (w459726 (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - w669257 - θ))).w324956 g q ⊓
          (w459726 (0 : M.F) q).step ((n - i : ℕ) : ℝ) := sup_inf_assoc_of_le _ w899486
      _ ≤ _ := sup_le hU hJC
  unfold w223023
  rw [Nat.sub_add_cancel hn]
  refine sup_le ?_ hU
  rw [v747052.Sub.v750146]
  unfold w408787
  refine iSup₂_le fun i hi => ?_
  have w264240 := (w378092 i hi).1
  rw [← v747052.Sub.v750146, v747052.Sub.v708928,
    w042289.w250377 _ (by rw [natDegree_X_pow]; omega), ← pow_add,
    show n - 2 * w669257 + (2 * w669257 - i) = n - i by omega]
  exact hV i hi

end w920300.w403676.v774328.w175802
