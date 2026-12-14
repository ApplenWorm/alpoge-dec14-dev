import P.M04338
import P.M02636

namespace w403962.w820376.w057328
open w439130 w439130.V w357961 w357961.w560388.w846893 MvPolynomial NumberField Module _root_.w351061
  Height w439130.V.w618655
open w357961.w080701 (w702044)
open w439130.v896959 (w168457 w627752)
open Fintype (card)

theorem w586498 {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w069882 {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : w596923 g P) (hg : g ≤ g') : w596923 g' P :=
  ⟨h.1.trans hg, fun j => w586498 (h.2 j) hg⟩

theorem w344077 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : w413887 γ ι ζ φ} (h :
    w003258.w080016 g 𝒜)
    (hg : g ≤ g') : w003258.w080016 g' 𝒜 :=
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

theorem w988879 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G')
    {s n k d w289069 w537118 w332101 Hc g1 w536022 w015617 km w731638 : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (w615323 : w289069 ≤ s)
    (hsa : w537118 = s + a) (w044020 : w332101 = s + n * k)
    (w069535 : Hc = w820376.v469580.v534810.w891831 G w537118) (hg1 : g1 = Hc + w537118 + n * k)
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

theorem w850477 {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

theorem w543418 {P P' sz d w289069 w536022 : ℕ} {δ w551051 : ℝ} (hP : 1 ≤ P)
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
end w403962.w820376.w057328
