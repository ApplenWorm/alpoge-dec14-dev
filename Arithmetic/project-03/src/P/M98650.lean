import P.M46906
import P.M48747

noncomputable section
namespace w439130.V.v817492
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217 Height
open w439130.V w439130.V.v801307
open w439130.V.v801307.w914032 w439130.V.v801307.w817985
open w439130.V.w618655 w439130.V.w618655.v477383
open w357961.w080701 (w702044)
open w439130.v896959 (w168457 w627752)
open Fintype (card)

private theorem w586498 {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w069882 {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : w596923 g P) (hg : g ≤ g') : w596923 g' P :=
  ⟨h.1.trans hg, fun j => w586498 (h.2 j) hg⟩

private theorem w344077 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : v748001 γ ι ζ φ} (h : w420545 g 𝒜)
    (hg : g ≤ g') : w420545 g' 𝒜 :=
  ⟨w586498 h.1 hg, w069882 h.2.1 hg, fun f i => w069882 (h.2.2.1 f i) hg,
    fun f => w069882 (h.2.2.2 f) hg⟩

section w177257
variable {M x y i j : ℕ}
private theorem w720961 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem w911443 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

end w177257

section w057328
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem v190449 (hG : w976274 a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have w715732 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans w715732)
    _ ≤ G b := hG.2 b

private theorem w915896 (hG : w976274 a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact v190449 hG hE hx

private theorem w208898 (hG : w976274 a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => w915896 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem w245538 (hG : w976274 a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem w648878 {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem w419118 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

end w057328

private theorem w988879 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G')
    {s n k d w289069 w537118 w332101 Hc g1 w536022 w015617 km w731638 : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (w615323 : w289069 ≤ s)
    (hsa : w537118 = s + a) (w044020 : w332101 = s + n * k)
    (w069535 : Hc = w439130.v810589.v534810.w891831 G w537118) (hg1 : g1 = Hc + w537118 + n * k)
    (w194011 : w536022 ≤ G g1) (w249795 : w015617 = G w332101 + w537118)
    (w815056 : km = G w015617 + w536022 + 2 * d * w537118 * w537118 + d * w537118 + 2 * w537118 + k + 1)
    (hg3 : w731638 = km + G w332101 + 8 * (w537118 * w537118) + 8 * w537118 + 8) :
    G w731638 + (2 * d * w289069 + 1) * ((2 * (d + 1) * w536022 + 1) * s) ≤ G' s := by
  have hG : w976274 a G := hS.1
  have mono := w208898 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have w532320 : k ≤ G^[0] s := hk
  have w583986 : w537118 ≤ G^[1] s := by
    rw [hsa]
    exact w915896 hG 0 (by norm_num)
      (w720961 (by omega) (w648878 hs0) (w419118 le_rfl))
  have w169979 : w332101 ≤ G^[1] s := by
    rw [w044020]
    exact w915896 hG 0 (by norm_num) (w720961 (by omega) (w648878 hs0)
      (w911443 (w419118 hn) (w648878 w532320)))
  have w215840 : G w332101 ≤ G^[2] s := w245538 hG w169979
  have w322309 : G w537118 ≤ G^[2] s := w245538 hG w583986
  have w719467 : w537118 ≤ G^[2] s := w583986.trans (mono (by norm_num))
  have w053627 : k ≤ G^[2] s := w532320.trans (mono (by norm_num))
  have w643057 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := w648878 (a := a) w719467
  have w076372 := w648878 (a := a) w322309
  have w105579 := w720961 w643057 (w720961 w643057 p1 pS) (w911443 pS pS)
  have w358612 := w911443 w076372 w105579
  have w862949 := w720961 w643057 (w720961 w643057 p1 w358612) (w911443 pS pS)
  have w343697 := w720961 w643057 (w911443 (w720961 w643057 pS p1) w862949) w358612
  have w853196 : Hc = (w537118 + 1) * (1 + G w537118 * (1 + w537118 + w537118 * w537118) + w537118 * w537118) +
      G w537118 * (1 + w537118 + w537118 * w537118) := by rw [w069535]; rfl
  have w361797 : g1 ≤ G^[3] s := by
    rw [hg1, w853196]
    exact w915896 hG 2 (by norm_num) (w720961 w643057 (w720961 w643057 w343697 pS)
      (w911443 (w419118 hn) (w648878 w053627)))
  have w592672 : w015617 ≤ G^[3] s := by
    rw [w249795]
    exact w915896 hG 2 (by norm_num) (w720961 w643057 (w648878 w215840) pS)
  have w582187 : w536022 ≤ G^[4] s := w194011.trans (w245538 hG w361797)
  have w500167 : G w015617 ≤ G^[4] s := w245538 hG w592672
  have w018678 : w537118 ≤ G^[4] s := w583986.trans (mono (by norm_num))
  have w963490 : k ≤ G^[4] s := w532320.trans (mono (by norm_num))
  have w122819 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have w283865 : w289069 ≤ G^[4] s := w615323.trans (hs0.trans (mono (by norm_num)))
  have w529457 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have r2 : 2 ≤ (a + G^[4] s + 2) ^ 1 := by rw [pow_one]; omega
  have w293067 := w419118 (G := G) (s := s) (i := 4) hd
  have w810203 := w648878 (a := a) w018678
  have w517094 : km ≤ G^[5] s := by
    rw [w815056]
    have t1 := w720961 w529457 (w648878 w500167) (w648878 w582187)
    have t2 := w720961 w529457 t1 (w911443 (w911443 (w911443 r2 w293067) w810203) w810203)
    have w823203 := w720961 w529457 (w720961 w529457 t2 (w911443 w293067 w810203)) (w911443 r2 w810203)
    exact w915896 hG 4 (by norm_num) (w720961 w529457 (w720961 w529457 w823203 (w648878 w963490)) r1)
  have x1 := w720961 w529457 (w911443 (w911443 r2 w293067) (w648878 w283865)) r1
  have w838305 := w720961 w529457 (w911443 (w911443 r2 (w720961 w529457 w293067 r1)) (w648878 w582187)) r1
  have w888333 : (2 * d * w289069 + 1) * ((2 * (d + 1) * w536022 + 1) * s) ≤ G^[5] s :=
    w915896 hG 4 (by norm_num) (w911443 x1 (w911443 w838305 (w648878 w122819)))
  have w652804 : G w332101 ≤ G^[5] s := w215840.trans (mono (by norm_num))
  have w648886 : w537118 ≤ G^[5] s := w583986.trans (mono (by norm_num))
  have w553107 : 2 ≤ a + G^[5] s + 2 := by omega
  have w969214 : 8 ≤ (a + G^[5] s + 2) ^ 3 := by
    have := Nat.pow_le_pow_left w553107 3
    norm_num at this
    exact this
  have w014643 := w648878 (a := a) w648886
  have w266665 : w731638 ≤ G^[6] s := by
    rw [hg3]
    exact w915896 hG 5 (by norm_num) (w720961 w553107 (w720961 w553107 (w720961 w553107 (w720961 w553107
      (w648878 w517094) (w648878 w652804)) (w911443 w969214 (w911443 w014643 w014643))) (w911443 w969214 w014643)) w969214)
  have w900376 : G w731638 ≤ G^[7] s := w245538 hG w266665
  have w394813 : (2 * d * w289069 + 1) * ((2 * (d + 1) * w536022 + 1) * s) ≤ G^[7] s :=
    w888333.trans (mono (by norm_num))
  have w376869 : G w731638 + (2 * d * w289069 + 1) * ((2 * (d + 1) * w536022 + 1) * s) ≤ G^[8] s :=
    w915896 hG 7 (by norm_num) (w720961 (by omega) (w648878 w900376) (w648878 w394813))
  exact (w376869.trans (mono (by norm_num : 8 ≤ 9))).trans (hS.2 s)

private theorem w850477 {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

private theorem w543418 {P P' sz d w289069 w536022 : ℕ} {δ w551051 : ℝ} (hP : 1 ≤ P)
    (w450802 : 1 ≤ sz) (w578125 : 1 ≤ (sz : ℝ) * δ) (w402699 : 1 ≤ (P : ℝ) * w551051)
    (w489823 : P * (2 * d * w289069 + 1) * ((2 * (d + 1) * w536022 + 1) * sz) ≤ P') :
    ∃ w873201 : ℝ, 1 ≤ P' * w873201 ∧ 0 < w873201 ∧ w873201 ≤ 1 ∧ w873201 ≤ w551051 ∧ 2 * d * w289069 * w873201 ≤ w551051 ∧
      ((d : ℝ) + 1) * w536022 * w873201 ≤ δ / 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = P * (2 * d * w289069 + 1) * ((2 * (d + 1) * w536022 + 1) * sz) := ⟨_, rfl⟩
  have w633376 : 0 < B := by
    rw [hB]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have w885552 : (0 : ℝ) < B := by exact_mod_cast w633376
  have w969555 : (B : ℝ) = P * (2 * d * w289069 + 1) * ((2 * (d + 1) * w536022 + 1) * sz) := by
    rw [hB]; push_cast; ring
  have w586188 : 0 < w551051 := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg P)
  have w573328 : (1 : ℝ) ≤ sz := by exact_mod_cast w450802
  have w417284 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hX1 : (1 : ℝ) ≤ (2 * (d + 1) * w536022 + 1) * sz :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) w573328
  have w722820 : (1 : ℝ) ≤ P * (2 * d * w289069 + 1) :=
    one_le_mul_of_one_le_of_one_le w417284 (le_add_of_nonneg_left (by positivity))
  have hm : 1 / (B : ℝ) ≤ w551051 / (2 * d * w289069 + 1) := by
    rw [div_le_div_iff₀ w885552 (by positivity), one_mul, w969555]
    have h1 : (1 : ℝ) * (2 * d * w289069 + 1) * 1 ≤
        (P * w551051) * (2 * d * w289069 + 1) * ((2 * (d + 1) * w536022 + 1) * sz) := by
      gcongr
    linarith
  refine ⟨1 / B, ?_, by positivity, ?_,
    hm.trans (div_le_self w586188.le (le_add_of_nonneg_left (by positivity))), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ w885552, one_mul]
    exact_mod_cast hB ▸ w489823
  · rw [div_le_one w885552]; exact_mod_cast w633376
  · have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this + h0
  · have hm : 1 / (B : ℝ) ≤ δ / (2 * (d + 1) * w536022 + 1) := by
      rw [div_le_div_iff₀ w885552 (by positivity), one_mul, w969555]
      have h1 : (1 : ℝ) * (2 * (d + 1) * w536022 + 1) * 1 ≤
          (P * (2 * d * w289069 + 1)) * (2 * (d + 1) * w536022 + 1) * (sz * δ) := by
        gcongr
      linarith
    have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this / 2 + h0 / 2

theorem w548007 : w100131 := by
  intro a G G' hS w729032 merge w215121 input w230345 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d sz Q δ C0 r
    hW hn w097087 w694876 w694793 hsize hcover w578125 w376090 w655215
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have w727006 : w291650 := w692435
  obtain ⟨-, -, denominator⟩ := w162168 w692435
  have w450802 : 1 ≤ sz := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero, zero_mul] at w578125; linarith
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have w592445 : card γ ≤ sz := by omega
  obtain ⟨w537118, hsa⟩ : ∃ w537118 : ℕ, w537118 = sz + a := ⟨_, rfl⟩
  have w571806 : sz ≤ w537118 := by omega
  have w044461 : card γ ≤ w537118 := by omega
  have w880902 : card (σ ⊕ ν) ≤ w537118 := by rw [Fintype.card_sum]; omega
  obtain ⟨w332101, w044020⟩ : ∃ w332101 : ℕ, w332101 = sz + n * k := ⟨_, rfl⟩
  obtain ⟨den, cof, num, w105987, w473490, hnum, hpres⟩ :=
    w215121 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e w332101 hW (by omega) (w344077 hcover (by omega))
  obtain ⟨w015617, w249795⟩ : ∃ w015617 : ℕ, w015617 = G w332101 + w537118 := ⟨_, rfl⟩
  obtain ⟨Hc, w069535⟩ : ∃ Hc : ℕ, Hc = w439130.v810589.v534810.w891831 G w537118 := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ, g1 = Hc + w537118 + n * k := ⟨_, rfl⟩
  obtain ⟨w536022, w062718, w194011⟩ :=
    merge ζ φ d (n * k) g1 (Hc : ℝ) (by omega) (by exact_mod_cast (by omega : Hc ≤ g1))
  obtain ⟨km, w815056⟩ : ∃ km : ℕ, km = G w015617 + w536022 + 2 * d * w537118 * w537118 + d * w537118 + 2 * w537118 + k + 1 :=
    ⟨_, rfl⟩
  have w009056 : G w015617 ≤ km := by omega
  have w058584 : k + 1 ≤ km := by omega
  have w328261 : 0 < km := by omega
  have w844260 : (w536022 : ℝ) ≤ km := by exact_mod_cast (show w536022 ≤ km by omega)
  have w633647 : 2 * d * Fintype.card (σ ⊕ ν) * (sz : ℝ) ≤ km := by
    have h1 : 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ 2 * d * w537118 * w537118 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ w880902) w571806
    exact_mod_cast (show 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ km by omega)
  have w972647 : (d : ℝ) * Fintype.card γ ≤ km := by
    have h1 : d * Fintype.card γ ≤ d * w537118 := Nat.mul_le_mul_left _ w044461
    exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have w837573 : (0 : ℝ) < km := by exact_mod_cast w328261
  have w866273 : 1 / (km : ℝ) ≤ δ / 2 := by
    have h1 : (2 * sz : ℝ) ≤ km := by exact_mod_cast (show 2 * sz ≤ km by omega)
    rw [div_le_div_iff₀ w837573 two_pos]
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  obtain ⟨w731638, hg3⟩ : ∃ w731638 : ℕ, w731638 = km + G w332101 + 8 * (w537118 * w537118) + 8 * w537118 + 8 := ⟨_, rfl⟩
  have w657840 : n + km + d + e + card (Option γ) + card (v810589 (σ ⊕ ν) φ) + card (v834387 ζ φ) +
      card (Option σ) ≤ w731638 := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have h2 : card φ * (2 * card ζ) ≤ 2 * (w537118 * w537118) := by
      have := Nat.mul_le_mul (show card φ ≤ w537118 by omega) (show card ζ ≤ w537118 by omega)
      calc card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
        _ ≤ 2 * (w537118 * w537118) := by omega
    omega
  have w274796 : card (Option σ) + d ≤ a := by rw [Fintype.card_option]; omega
  obtain ⟨w551051, w402699, w049457⟩ := w729032 (Option γ) (v810589 (σ ⊕ ν) φ) (v834387 ζ φ) (Option σ) den
    num v810589.v412643 (.inr (.inr 0)) n km d e w731638 Q r w274796 hn w328261 w657840
    (w586498 w105987 (by omega)) (fun l => w586498 (hnum l) (by omega)) w655215
  have hE := w988879 hS (w289069 := card γ) (show n ≤ a by omega) (show d ≤ a by omega)
    (show k ≤ sz by omega) w592445 hsa w044020 w069535 hg1 w062718 w249795 w815056 hg3
  have w489823 : (Q + 2) ^ G w731638 * (2 * d * card γ + 1) * ((2 * (d + 1) * w536022 + 1) * sz) ≤
      (Q + 2) ^ G' sz := by
    rw [mul_assoc]; exact w850477 hE
  have w621229 : 1 ≤ (((Q + 2) ^ G w731638 : ℕ) : ℝ) * w551051 := by push_cast; exact w402699
  obtain ⟨w873201, w358481, w425593, w897975, w020675, w048134, w013169⟩ :=
    w543418 (Nat.one_le_pow _ _ (by omega)) w450802 w578125 w621229 w489823
  refine ⟨w873201, by push_cast at w358481; exact w358481, ?_⟩
  intro F _ _ hd J c t ϑ pa pb hdisc hI hc w654578 w370961 hD w432456 hβ hfin hinf horder
  have w331450 : w627752 F ≤ w873201 * J := hdisc
  have w148091 : 1 ≤ w627752 F := (w727006 F).1
  have w632629 : 0 < J := pos_of_mul_pos_right (by linarith) w425593.le
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left w632629.le w897975
    linarith
  have w036293 : w627752 F ≤ J := w331450.trans (mul_le_of_le_one_left w632629.le w897975)
  have w721259 : ∀ x : 𝓞 F, 0 ≤ w168457 x := fun x => ((w727006 F).2 x 0).2.2.2.1
  have w509994 : ∀ m : ℤ, w168457 (m : 𝓞 F) = v023688 m := fun m => ((w727006 F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have w413845 : C0 * J ≤ sz * J := mul_le_mul_of_nonneg_right w376090 w632629.le
  have w351939 : (sz : ℝ) * J ≤ w537118 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast w571806) w632629.le
  have w277847 : ∀ j, ht (c j) ≤ J := fun j => (hc j).trans (mul_le_of_le_one_left w632629.le w897975)
  have htJ : ∀ l, ht (t l) ≤ sz * J := fun l => (w654578 l).trans w413845
  have w554324 : ht ϑ ≤ sz * J := w370961.trans w413845
  have hquot : ∀ P, w596923 sz P → ht (w930919 c t ϑ P / w021680 c t 𝒜.D) ≤ Hc * J :=
    fun P hP => w069535 ▸ w439130.v810589.v534810.w148895 quot (w586498 hcover.1 w571806)
      (w069882 hP w571806) w044461 w880902 c t ϑ J hJ1 w277847 (fun l => (htJ l).trans w351939)
      (w554324.trans w351939)
  have hz : ∀ f i, ht (w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D) ≤ Hc * J :=
    fun f i => hquot _ (hcover.2.2.1 f i)
  have w312551 : ∀ f, w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D ≠ 0 ∧
      ht (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) ≤ Hc * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hquot _ (hcover.2.2.2 f)⟩
  obtain ⟨w102596, w281531, w882282, w385388, hyc⟩ := denominator F γ c
  obtain ⟨w417231, w595534, w745876, w249528, w500833⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (w873201 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, w873201 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (sz : ℝ) * J :=
        Finset.sum_le_sum fun l _ => (w654578 l).trans w413845
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w365406 : Real.log w102596 ≤ d * (Fintype.card γ * (w873201 * J)) := by
    rw [← hdR]; exact w385388.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have w430943 : ∀ g, w168457 (w281531 g) ≤ 2 * d * (Fintype.card γ * (w873201 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have w768488 : Real.log w417231 ≤ d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by
    rw [← hdR]; exact w249528.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have w639003 : ∀ l, w168457 (w595534 l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (w500833 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have w261530 : w168457 (w102596 : 𝓞 F) = Real.log w102596 := by
    rw [← w154764 w102596 w882282, ← w509994]; norm_cast
  have w860208 : w168457 (w417231 : 𝓞 F) = Real.log w417231 := by
    rw [← w154764 w417231 w745876, ← w509994]; norm_cast
  have w715338 : 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right w633647 w632629.le
    linarith
  obtain ⟨nn, ww, w580876, gg, U, M, μ, w773892, w698586, w653346, hyg, w359384, w984884, w416294, w340323, w646646, w527116, w491374, hS0, w759487,
    hnorm⟩ :=
    w194011 F hd J (fun f i => w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D)
      (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) pa pb w036293 hz w312551 hfin hinf
  obtain ⟨w085608, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have w221587 : 0 ≤ w773892 := (w721259 _).trans (w653346 w085608 true).2.1
  have w854187 : 0 ≤ w698586 := (w721259 _).trans (hyg w085608).1
  let x : v810589 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (w417231 : 𝓞 F) w595534)
    (Sum.elim
      (fun q => if q.2 = 2 then w580876 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : v834387 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let w476996 : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (w102596 : 𝓞 F) w281531
  let τ : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then w698586 / J else if q.2 = 3 then (km : ℝ) else w773892 / J)
        (fun j => if j = 0 then (km : ℝ) else w168457 M / J)))
    (fun o => o.elim (km : ℝ) fun _ => w773892 / J)
  have hxd : ∀ f s, x (v810589.v796865 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = w580876 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (w281531 g) = algebraMap (𝓞 F) F (w102596 : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (w595534 l) = algebraMap (𝓞 F) F (w417231 : 𝓞 F) * t l
      rw [map_natCast]; exact (w500833 l).1) w432456
  dsimp only at hP
  obtain ⟨w248341, -, w286332⟩ := hP
  have w328628 := fun j s => w980571 (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (w021680 c t 𝒜.D)
    (fun f => w930919 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (v810589.v796865 f true)) ^ (n * k) /
        (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) =
      ∑ f, (w580876 f : F) * nn f true ^ (n * k) / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have w578794 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (v810589.v796865 f false)) ^ (n * k) /
        (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have w728137 : ∏ f, w930919 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have w713276 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (w021680 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine w248341.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (w713276 (Nat.cast_ne_zero.mpr w882282.ne'))
    · exact isUnit_iff_ne_zero.mpr (w713276 (Nat.cast_ne_zero.mpr w745876.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (w713276 (w653346 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (w713276 w416294)
      · exact isUnit_iff_ne_zero.mpr (w713276 w646646)
    · rw [w328628, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero w728137 hS0)
  have hden : algebraMap (𝓞 F) F (w021680 c' x den) =
      w021680 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    w890621 _ _ _
  have hrel := (w286332 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change w021680 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D) := ((w653346 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [w328628, w328628, hS, w578794]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, w930919 c t ϑ (𝒜.β f)) * w759487⟩
  have w023701 : (w536022 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right w844260 w632629.le
  have w277847 : 2 * ((d : ℝ) * (Fintype.card γ * (w873201 * J))) ≤ w551051 * J := by
    have := mul_le_mul_of_nonneg_right w048134 w632629.le
    linear_combination this
  have w574633 : 0 ≤ (d : ℝ) * (Fintype.card γ * (w873201 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by positivity
  have w167635 : w980936 den num km w551051 J c' w476996 τ (w102596 : ℤ) := by
    refine ⟨w331450.trans (mul_le_mul_of_nonneg_right ?_ w632629.le), ?_, ?_, ?_, ?_, ?_⟩
    · exact w020675
    · intro o
      cases o with
      | none =>
        change w168457 (w102596 : 𝓞 F) ≤ w551051 * J
        rw [w261530]
        linear_combination w365406 + w574633 + w277847
      | some g =>
        change w168457 (w281531 g) ≤ w551051 * J
        linear_combination w430943 g + w277847
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change w168457 (w417231 : 𝓞 F) ≤ km * J
          rw [w860208]
          linear_combination w768488 + hpost + w715338
        | some l =>
          exact ⟨(w639003 l).trans w715338, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change w168457 (nn f false) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (w653346 f false).2.1
          · change w773892 / J ≤ km
            rw [div_le_iff₀ w632629]; exact w359384.trans w023701
        · refine ⟨?_, ?_⟩
          · change w168457 (nn f true) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (w653346 f true).2.1
          · change w773892 / J ≤ km
            rw [div_le_iff₀ w632629]; exact w359384.trans w023701
        · refine ⟨?_, ?_⟩
          · change w168457 (w580876 f) ≤ w698586 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (hyg f).1
          · change w698586 / J ≤ km
            rw [div_le_iff₀ w632629]; exact w984884.trans w023701
        · refine ⟨?_, le_rfl⟩
          change w168457 (gg f) ≤ km * J
          exact (hyg f).2.trans w023701
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change w168457 U ≤ km * J
          exact w340323.trans w023701
        · refine ⟨?_, ?_⟩
          · change w168457 M ≤ w168457 M / J * J
            rw [div_mul_cancel₀ _ w632629.ne']
          · change w168457 M / J ≤ km
            rw [div_le_iff₀ w632629]
            exact (w527116.trans (mul_le_mul_of_nonneg_left w036293 (Nat.cast_nonneg w536022))).trans w023701
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change w168457 μ ≤ km * J
          exact w491374.trans w023701
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change w168457 (ww f s i) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact ((w653346 f s).2.2 i).2
          · change w773892 / J ≤ km
            rw [div_le_iff₀ w632629]; exact w359384.trans w023701
    · intro h0
      have w918091 : w021680 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, w918091, map_zero])
    · intro l
      change w021680 c' x den * w' l = w021680 c' x (num l)
      apply inj
      rw [map_mul, hden, w890621]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr w882282.ne', ?_⟩
      rw [w154764 w102596 w882282]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left w632629.le w897975)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right w972647 w632629.le
      linear_combination w365406 + h1 + h2
  have w950555 : 0 ≤ w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J) := by
    have := w721259 M
    positivity
  have w572919 : ((d : ℝ) * (w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J)) + 1 / km) * J ≤
      v023688 (Algebra.norm ℤ (w476996 (.inl (.inr (.inr 0))))) := by
    change _ ≤ v023688 (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J)) + 1 / km) * J =
        d * w168457 M + d * (w698586 + ((n * k : ℕ) : ℝ) * w773892) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * w168457 M ≤ d * (w536022 * w627752 F) := mul_le_mul_of_nonneg_left w527116 (Nat.cast_nonneg d)
    have w978127 : ((d : ℝ) + 1) * w536022 * w627752 F ≤ ((d : ℝ) + 1) * w536022 * (w873201 * J) :=
      mul_le_mul_of_nonneg_left w331450 (by positivity)
    have h_c : ((d : ℝ) + 1) * w536022 * w873201 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right w013169 w632629.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right w866273 w632629.le
    linear_combination hnorm + horder + h_a + w978127 + h_c + h_e
  have w887369 : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (w102596 : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (w357961.w080701.w702044 p), v861911 p _ n (specialize (s ∘ c') den)
        (fun l => specialize (s ∘ c') (num l)) v810589.v412643 (.inr (.inr 0)) τ
        (w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J)) e km := by
    intro p _ hp w237598 s
    have w426988 : ¬ p ∣ w102596 := fun h => w237598 (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (w102596 : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (w102596 : WittVector p (w357961.w080701.w702044 p)).coeff 0 =
          WittVector.constantCoeff (w102596 : WittVector p (w357961.w080701.w702044 p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => w426988 ((CharP.cast_eq_zero_iff (w357961.w080701.w702044 p) p w102596).mp h0)
    have hu : s (w102596 : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have w577065 := w062239 hI w102596 w281531 (fun g => (hyc g).1) s _ hu
    have himp := w694793 p (by omega) _ w577065
    have w673740 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (w281531 g)) := fun g => by
      change s (w281531 g) = s (w102596 : 𝓞 F) * (↑hsN.unit⁻¹ * s (w281531 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (v810589.v796865 f true)) ≤ w773892 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ w698586 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ w773892 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    have : Nonempty φ := ⟨w085608⟩
    exact input γ σ ν ζ φ 𝒜 n k e w015617 den cof num hn hW hpres (by omega)
      (w344077 hcover (by omega)) (w586498 w105987 (by omega))
      (w586498 w473490 (by omega)) (fun l => w586498 (hnum l) (by omega)) p (s ∘ c') _
      w673740 himp τ (w773892 / J) (w698586 / J) (div_nonneg w221587 w632629.le) hτ km w009056
  have w365541 := w049457 F hd J _ c' w476996 τ (w102596 : ℤ) w167635 w950555 w572919 w887369
  exact w302894 w727006 _ (w417231 : 𝓞 F) (Nat.cast_ne_zero.mpr w745876.ne')
    (fun l => w595534 (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (w500833 (.inl l)).1) w365541

end w439130.V.v817492

