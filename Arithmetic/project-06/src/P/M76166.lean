import P.M04187
import P.M48751

noncomputable section
namespace w439130.V.w121505
open MvPolynomial NumberField Module Matrix w439130.V.v817492 w439130.V.w618655 w439130.v896959
open w439130.w966260.w930355 (v721114 w526300)
open w351061 (ht)
open Fintype (card)

namespace w201844

theorem w071623 {σ : Type} {g X : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : v992012 g P) :
    v721114 X g P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hX g)⟩

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w069882 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : w596923 g q)
    (hg : g ≤ g') : w596923 g' q :=
  ⟨h.1.trans hg, fun k => w586498 (h.2 k) hg⟩

theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : w536890 e t) (he : e ≤ e') :
    w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w586498 hb he, hz⟩

theorem w946986 {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : w156643 γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g g' : ℕ} (h : 𝒮.v074912 ρ g) (hg : g ≤ g') : 𝒮.v074912 ρ g' :=
  ⟨h.1.trans hg, w069882 h.2.1 hg, w069882 h.2.2.1 hg,
    fun l => w069882 (h.2.2.2.1 l) hg, fun i => w586498 (h.2.2.2.2 i) hg⟩

theorem w819006 {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : w156643 γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (h : 𝒮.v074912 0 g) (hρ : ∀ i, v992012 g (ρ i)) : 𝒮.v074912 ρ g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hρ⟩

theorem w345359 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    w526300 (rename E P) = w526300 P := by
  classical
  unfold w526300
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem w313065 {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ} (h : v721114 X b P) :
    v721114 X b (rename E P) := by
  refine ⟨?_, (w345359 E P).le.trans h.2⟩
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]
  exact h.1

theorem w222390 {F ι : Type} [Field F] {s r : ℕ} {x : ι → F} {A : Matrix (Fin s) ι F}
    {ν : Matrix (Fin r) ι F} {q q' : F → Prop} (h : v354052 x A ν q) (hq : ∀ t, q t → q' t) : v354052 x A ν q' := by
  obtain ⟨B, hB, w573381⟩ := h
  exact ⟨B, hB, fun b y hy l => hq _ (w573381 b y hy l)⟩

theorem w650830 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ} {x : σ ⊕ ι → F}
    {V : Matrix σ (σ ⊕ ι) F} {A : Matrix (Fin s) (σ ⊕ ι) F} {Λ Λ' : ℝ} (h : w398864 x V A Λ) (hΛ : Λ ≤ Λ') :
    w398864 x V A Λ' := by
  obtain ⟨r, Γ, m, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r, Γ, m, h1, h2, h3.trans hΛ, h4,
    fun w => w222390 (h5 w) fun t ht => ht.trans (Real.exp_le_exp.2 hΛ)⟩

theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w826996 (n : ℕ) : 2 ^ n + 2 ≤ 2 ^ (n + 2) := by
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  have := Nat.one_le_two_pow (n := n)
  omega

theorem w318274 (g : ℕ) : 2 + g ^ 2 ≤ 2 ^ (2 * g + 2) := by
  have h1 : g ^ 2 ≤ 2 ^ (2 * g) := by
    calc g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 2 ^ (2 * g) := by rw [← pow_mul, mul_comm]
  have h2 := Nat.one_le_two_pow (n := 2 * g)
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

theorem w046276 {n g Q S : ℕ} (hn : n ≤ Q) (hg : g ≤ Q) (w403273 : 8 * Q + 14 ≤ S) :
    3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) ≤ 2 ^ S := by
  calc 3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2))
      ≤ 2 ^ 2 * (2 ^ (n + 2)) ^ 5 * (2 ^ n * 2 ^ (2 * g + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (w826996 n) 5))
          (Nat.mul_le_mul le_rfl (w318274 g))
    _ = 2 ^ (2 + (n + 2) * 5 + (n + (2 * g + 2))) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w490388 {n g Q S X : ℕ} (hX : 2 ≤ X) (hn : n ≤ Q) (hg : g ≤ Q) (w403273 : 8 * Q + 14 ≤ S) {γ : Type}
    [Fintype γ] (hγ : card γ ≤ g) (h : γ → ℝ) (hh : ∀ k, h k ≤ g * Real.log X) :
    3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k)) ≤ 2 ^ S * Real.log X := by
  have w463900 : (1 : ℝ) / 2 ≤ Real.log X :=
    (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hsum : ∑ k, h k ≤ g * (g * Real.log X) := by
    calc ∑ k, h k ≤ ∑ _k : γ, (g * Real.log X) := Finset.sum_le_sum fun k _ => hh k
      _ = card γ * (g * Real.log X) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * Real.log X) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by positivity)
  have h1 : 1 + ∑ k, h k ≤ ((2 + g ^ 2 : ℕ) : ℝ) * Real.log X := by push_cast; nlinarith
  have w083233 : ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
    exact_mod_cast w046276 hn hg w403273
  calc 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k))
      ≤ 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (((2 + g ^ 2 : ℕ) : ℝ) * Real.log X)) := by gcongr
    _ = ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) * Real.log X := by push_cast; ring
    _ ≤ ((2 ^ S : ℕ) : ℝ) * Real.log X := by gcongr
    _ = 2 ^ S * Real.log X := by push_cast; ring

theorem w142747 (hF : w575420) (a L : ℕ) :
    (w522146 ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L + w353121 a 1 + 2 * w353121 a 2)) ≤
      size (L + w353121 a 1 + 3 * w353121 a 2) := by
  have h0 := (hF ((a + 1) ^ (a + 1))).2.1 (9 ^ 5) (size (L + w353121 a 1 + 2 * w353121 a 2))
  refine h0.trans ?_
  clear h0
  generalize hi : 9 ^ 5 = i
  have hi' : i = 59049 := by rw [← hi]; norm_num
  subst hi'
  generalize hM : L + w353121 a 1 + 2 * w353121 a 2 = M
  have w009678 : w353121 a 2 = 1000000 * ((a + 1) * (a + 1)) := by simp only [w353121]; ring
  have hL2 : L + w353121 a 1 + 3 * w353121 a 2 = M + w353121 a 2 := by omega
  rw [hL2]
  generalize hb : a + 1 = b at w009678 ⊢
  generalize hB : b * b = B at w009678
  have hb1 : 1 ≤ b := by omega
  have hB1 : 1 ≤ B := by rw [← hB]; exact Nat.mul_pos hb1 hb1
  have w917417 : b ^ b ≤ 2 ^ B := by
    calc b ^ b ≤ (2 ^ b) ^ b := Nat.pow_le_pow_left Nat.lt_two_pow_self.le b
      _ = 2 ^ B := by rw [← pow_mul, hB]
  have w332441 : B + 1 ≤ 2 ^ M := by
    have h4 : B + 1 ≤ M := by omega
    exact h4.trans (Nat.lt_two_pow_self (n := M)).le
  have hsize : b ^ b + 2 ≤ size M := by
    have h2 : 2 ^ B + 2 ≤ 2 ^ (B + 1) := by
      have h5 : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB1
      rw [pow_succ]; rw [pow_one] at h5; omega
    exact (Nat.add_le_add_right w917417 2).trans (h2.trans (Nat.pow_le_pow_right (by norm_num) w332441))
  have hsum : b ^ b + size M + 2 ≤ 2 ^ 2 ^ (M + 1) := by
    have h3 : 2 ^ 2 ^ (M + 1) = size M * size M := by
      unfold size; rw [pow_succ, pow_mul, sq]
    rw [h3]
    have := w366709 M
    nlinarith
  have hE : (b ^ b + 11) ^ (2 * 59049) ≤ 2 ^ ((B + 4) * (2 * 59049)) := by
    have w911673 : b ^ b + 11 ≤ 2 ^ (B + 4) := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num]
      have := Nat.one_le_two_pow (n := B)
      omega
    exact (Nat.pow_le_pow_left w911673 _).trans (by rw [← pow_mul])
  unfold size
  calc (b ^ b + 2 ^ 2 ^ M + 2) ^ (b ^ b + 11) ^ (2 * 59049)
      ≤ (2 ^ 2 ^ (M + 1)) ^ 2 ^ ((B + 4) * (2 * 59049)) :=
        (Nat.pow_le_pow_left hsum _).trans (Nat.pow_le_pow_right (by positivity) hE)
    _ = 2 ^ 2 ^ (M + 1 + (B + 4) * (2 * 59049)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ (M + w353121 a 2) := by
        refine Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) ?_)
        rw [w009678]
        omega

theorem w949211 (a : ℕ) : w353121 a 1 + 3 * w353121 a 2 + w353121 a 3 + 2 ≤ w353121 a 4 ∧ 1 ≤ w353121 a 1 := by
  have h1 : 1000 ≤ w353121 a 1 := by simp only [w353121, pow_one]; omega
  have hk : ∀ k, 1000 * w353121 a k ≤ w353121 a (k + 1) := fun k => by
    rw [w441069]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : 1000 * w353121 a 1 ≤ w353121 a 2 := hk 1
  have h3 : 1000 * w353121 a 2 ≤ w353121 a 3 := hk 2
  have h4 : 1000 * w353121 a 3 ≤ w353121 a 4 := hk 3
  omega

theorem w461751 {F σ : Type} [Field F] {r s : ℕ} (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (e : Fin s ↪ σ)
    (x : σ ⊕ Fin r → F) (ξ : σ ⊕ Fin r → 𝒢.K) (w596079 : 𝒢.z.val ∘ ξ = x) (w901032 : ξ ∘ .inl ∘ e = 𝒢.T ∘ j) {X' B : ℕ}
    (hno : ¬ ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ v721114 X' (size B) H ∧ aeval (x ∘ .inl ∘ e) H = 0)
    {a Y L' k : ℕ} (hs : 𝒢.s ≤ a) (w073567 : a ≤ L') (hY : 2 ≤ Y) (hYX : Y ≤ X') (hk : L' + w353121 a k ≤ B) :
    𝒢.w131981 a Y L' k := by
  refine ⟨hs, w073567, hY, fun H hH w387345 w000881 => hno ⟨rename j.symm H, ?_, ?_, ?_⟩⟩
  · exact fun h0 => hH (rename_injective _ j.symm.injective (by simpa using h0))
  · exact w313065 j.symm (w920146 (by omega) hYX (w666759 hk) w387345)
  · have w990265 : (x ∘ .inl ∘ e) ∘ j.symm = 𝒢.z.val ∘ 𝒢.T := by
      funext i
      have h1 := congrFun w901032 (j.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      simp only [Function.comp_apply, ← w596079, h1]
    rw [aeval_rename, w990265]
    exact w000881

end w201844

open w201844 in
theorem w502314 : w201844 := by
  intro w479239 _ w308588 w703184 w527068 w319278 w955124 w124500 w387560
  intro F σ _ _ _ _ a X L r s e ρ P x V A hcard w073567 hX hx hρ hT hA w190548 hP S
  obtain ⟨w148024, hc1⟩ := w949211 a
  have w634888 : card σ + r ≤ a := by omega
  obtain ⟨𝒢, j, ξ, hU, w596079, w901032, w117854, hrows⟩ :=
    w308588 F σ a X L r s e ρ P x V A w634888 w073567 hX hx (fun i => w071623 hX (hρ i)) hT hA w190548 hP
  by_cases hrel : ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ v721114 (X ^ 2 ^ S) S H ∧ aeval (x ∘ .inl ∘ e) H = 0
  · exact Or.inr (Or.inl hrel)
  have w671154 : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  have hss : 𝒢.s = s := by simpa using (Fintype.card_congr j).symm
  have hsa : 𝒢.s ≤ a := by omega
  have w477127 : X ≤ X ^ 2 ^ S := Nat.le_self_pow (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos S)) X
  have hX' : 2 ≤ X ^ 2 ^ S := hX.trans w477127
  have ready : ∀ {Y L' k : ℕ}, a ≤ L' → 2 ≤ Y → Y ≤ X ^ 2 ^ S → L' + w353121 a k ≤ L + w353121 a 4 →
      𝒢.w131981 a Y L' k :=
    fun w410137 hY hYX hk => w461751 𝒢 j e x ξ w596079 w901032 hrel hsa w410137 hY hYX hk
  obtain ⟨L1, w831488⟩ : ∃ L1, L1 = L + w353121 a 1 := ⟨_, rfl⟩
  have w832279 : 𝒢.w131981 a X L 3 := ready w073567 hX w477127 (by omega)
  have w283358 : 𝒢.w131981 a X L1 2 := ready (by omega) hX w477127 (by omega)
  have w132081 : 𝒢.w131981 a (X ^ 2 ^ S) (L1 + 3 * w353121 a 2) 3 := ready (by omega) hX' le_rfl (by omega)
  have w721042 : 𝒢.v502187 a X L1 ξ := by rw [w831488]; exact hU
  obtain ⟨γ, _, 𝒮, c, ϑ, w712974, hc, w370961, hgen, hvalid⟩ := w703184 F σ 𝒢 a X L1 s r e j ξ w283358 w721042 w901032
  have hg2 : size (L1 + 2 * w353121 a 2) ≤ size (L1 + 3 * w353121 a 2) := w666759 (by omega)
  have w966046 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have w823810 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have w766068 : Real.log ((X ^ 2 ^ S : ℕ) : ℝ) = 2 ^ S * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have w345303 : Real.log X ≤ Real.log ((X ^ 2 ^ S : ℕ) : ℝ) :=
    Real.log_le_log w966046 (by exact_mod_cast w477127)
  obtain ⟨hreg, w721131, w784412, w477261⟩ := w527068 F γ σ 𝒢 a (X ^ 2 ^ S) (L1 + 3 * w353121 a 2) s r j ξ 𝒮 c ϑ w132081
    (𝒢.v339674 le_rfl (by omega) w477127 (by omega) w721042) (w946986 w712974 hg2)
    (fun k => (hc k).trans (mul_le_mul (by exact_mod_cast hg2) w345303 w823810 (Nat.cast_nonneg _)))
    (𝒢.w781718 (by omega) w477127 le_rfl w370961) hgen
  have ht' : (x ∘ .inl) ∘ e = 𝒢.z.val ∘ 𝒢.T ∘ j := by
    funext i
    rw [← w596079]
    exact congrArg 𝒢.z.val (congrFun w901032 i)
  have hcx : 𝒮.v724479 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = x := w721131.trans w596079
  have w977443 : L ≤ L1 + 2 * w353121 a 2 := by omega
  have hfin : finrank ℚ F ≤ size (L1 + 2 * w353121 a 2) :=
    (by omega : finrank ℚ F ≤ L).trans ((v986156 L).trans (w666759 w977443))
  have w462571 : (card σ + r + 1) ^ (card σ + 1) ≤ (a + 1) ^ (a + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have w581974 : 𝒮.v074912 ρ (size (L1 + 2 * w353121 a 2)) :=
    w819006 w712974 fun i => w586498 (hρ i) (w666759 w977443)
  have w537471 : 𝒮.v703907 (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) := by rw [ht']; exact hreg
  have w846698 : 𝒮.v724479 (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) ∘ .inl = x ∘ .inl := by
    rw [ht', hcx]
  have w293824 : (w522146 ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * w353121 a 2)) ≤ size (L1 + 3 * w353121 a 2) := by
    rw [w831488]; exact w142747 w479239 a L
  have w403273 : size (L1 + 3 * w353121 a 2) ≤ S := w666759 (by omega)
  rcases w955124 ((a + 1) ^ (a + 1)) F γ σ s r (size (L1 + 2 * w353121 a 2)) e 𝒮 ρ c (x ∘ .inl) (𝒢.z.val ϑ) hfin w462571
    w581974 (hvalid ρ w117854) w537471 w846698 with hex | hw
  · exact Or.inl (w211533 hex (Nat.pow_le_pow_right (by norm_num) (w293824.trans w403273)))
  refine Or.inr (Or.inr ?_)
  generalize (w522146 ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * w353121 a 2)) = n at hw w293824
  have w022392 : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => w552000 (c k)
  have h1 : (1 : ℝ) ≤ 2 ^ n * (1 + ∑ k, ht (c k)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  obtain ⟨z, w355847, hsome, w291879⟩ := w124500 γ σ s r _ 𝒮 ρ c _ h1 hw
  have hQ : 4 ≤ size (L1 + 3 * w353121 a 2) := by
    have := w666759 (show 1 ≤ L1 + 3 * w353121 a 2 by omega)
    simpa [size] using this
  have w943554 : size (L1 + 3 * w353121 a 2) ^ 4 ≤ S := by
    have h4 : size (L1 + 3 * w353121 a 2) ^ 4 = size (L1 + 3 * w353121 a 2 + 2) := by
      generalize L1 + 3 * w353121 a 2 = M
      unfold size; rw [pow_add, ← pow_mul]; norm_num
    rw [h4]; exact w666759 (by omega)
  have w008945 : 64 * size (L1 + 3 * w353121 a 2) ≤ size (L1 + 3 * w353121 a 2) ^ 4 := by
    calc 64 * size (L1 + 3 * w353121 a 2) = 4 ^ 3 * size (L1 + 3 * w353121 a 2) := by norm_num
      _ ≤ size (L1 + 3 * w353121 a 2) ^ 3 * size (L1 + 3 * w353121 a 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ 3)
      _ = size (L1 + 3 * w353121 a 2) ^ 4 := by ring
  have w757845 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤ 2 ^ S * Real.log X := by
    have w698199 : 8 * size (L1 + 3 * w353121 a 2) + 14 ≤ S := by omega
    have hb := w490388 hX w293824 hg2 w698199 w712974.1 (fun k => ht (c k)) hc
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb
  have w437587 : 0 ≤ 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) :=
    mul_nonneg (by positivity) (by linarith)
  have w827815 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤
      size (L1 + 3 * w353121 a 2) * Real.log ((X ^ 2 ^ S : ℕ) : ℝ) := by
    rw [w766068]
    have w146387 : (1 : ℝ) ≤ size (L1 + 3 * w353121 a 2) := by exact_mod_cast (by omega : 1 ≤ size (L1 + 3 * w353121 a 2))
    have hS0 : 0 ≤ (2 : ℝ) ^ S * Real.log X := mul_nonneg (pow_nonneg (by norm_num) _) w823810
    calc _ ≤ (2 : ℝ) ^ S * Real.log X := w757845
      _ = 1 * ((2 : ℝ) ^ S * Real.log X) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right w146387 hS0
  have w300391 := w319278 𝒢.K γ σ s r 𝒮 c (𝒢.T ∘ j) ϑ ξ z hgen hsome
  have w853819 := w477261 z (fun b k => (w355847 b k).trans w827815) w300391
  have hC := w387560 F γ σ s r e 𝒮 ρ (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ)
    (fun b k => (z b k : F)) V A _ w437587 (by rw [hcx]; exact hx) (by rw [hcx]; exact hT) w190548
    (fun i l => by rw [w784412 i l, hrows w832279 i, hcx, ← w596079]; rfl) w853819 (fun b => w291879 F _ _ hreg b)
  rw [hcx] at hC
  exact w650830 hC w757845

end w439130.V.w121505
