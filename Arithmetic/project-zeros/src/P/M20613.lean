module
public import P.M64247
public import P.M76010
import P.M41742

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w327440
open v747052.Sub w322504 w042289
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w540075 (p q : K[X]) (e e' : ℕ) : w165934 (p + q) e e' = w165934 p e e' + w165934 q e e' := by
  ext r i
  simp [w165934, add_mul]

theorem w203071 (c : K) (p : K[X]) (e e' : ℕ) : w165934 (C c * p) e e' = c • w165934 p e e' := by
  ext r i
  simp [w165934, mul_assoc]

theorem w858802 (p : K × K) {d j : ℕ} (h : j ≤ d) : w175413.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [w175413.w772498,
    Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * (X ^ j : K[X]).coeff i)]
  simp [coeff_X_pow, Nat.lt_succ_of_le h]

theorem w591810 (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    w781849 p e' * w165934 q e e' = w175413.val p m q • w781849 p e := by
  subst he
  ext u ⟨i, hi⟩
  have key := w175413.v939105 p hq (f' := X ^ i) (d' := e - 1) (by rw [natDegree_X_pow]; omega)
  rw [w858802 p (by omega : i ≤ e - 1), w175413.w772498 p (m + (e - 1)) (q * X ^ i),
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r),
    show m + (e - 1) + 1 = e + m by omega] at key
  simp only [Matrix.mul_apply, w781849, w165934, Matrix.smul_apply, smul_eq_mul]
  rw [show e + m - 1 = m + (e - 1) by omega,
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r), ← key]

theorem w620798 {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, w175413.val p m (X ^ j) ≠ 0 := by
  by_cases h2 : p.2 = 0
  · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
    exact ⟨m, le_rfl, by simp [w858802, h1]⟩
  · exact ⟨0, Nat.zero_le m, by rw [w858802 p (Nat.zero_le m)]; simp [h2]⟩

theorem w616728 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = w881701 g 0 * u + C c * w881701 g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := w175413.w024960 hg (w175413.v325187 (n + 2) p)
  rw [w175413.w335132] at hy
  have hpd : p.degree < (n + 2 : ℕ) :=
    (degree_le_of_natDegree_le hp).trans_lt (by norm_cast; omega)
  have hp' := w175413.w139590 hpd (w175413.w346564 g y) hy
  refine ⟨∑ j : Fin (n + 1), C (y j.succ) * (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (n - j)), y 0, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := w175413.w628479 g 0 j
    have := w175413.w628479 g 1 (n - j)
    omega
  · rw [hp', Fin.sum_univ_succ, Finset.mul_sum, add_comm (C (y 0) * _)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, show n + 2 - 1 - ((j : ℕ) + 1) = n - j by omega, pow_succ]
      ring
    · simp

theorem w680078 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    v663963 (w194193 g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (w165934 (w881701 g 0 ^ q) m (m + q)) := by
  refine w830202 ?_ fun x hx => ?_
  · ext i j
    exact congrFun (w175413.w983590 hg q (w175413.w600344 j)) i
  · obtain ⟨f, hf, rfl⟩ := w175413.w824963 x
    obtain ⟨u, hu, rfl⟩ := w175413.w871312 hg hf hx
    exact ⟨_, w175413.w414260 _ hu _⟩

section w731238
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem w259242 (h : ∀ j, v747052.v968609 𝒰 ι (A j)) : v747052.v968609 𝒰 ι (⨅ j, A j : M.Sub ι) := by
  rw [← Finset.inf_univ_eq_iInf]
  exact v747052.v968609.v592613 _ fun j _ => h j

theorem w359045 (h : ∀ j, v747052.v968609 𝒰 ι (A j)) : v747052.v968609 𝒰 ι (⨆ j, A j : M.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact v747052.v968609.v109439 _ fun j _ => h j
end w731238

section Maps
variable {ι κ J : Type} [Fintype ι] [Fintype κ]

private theorem v047842 (s t : Matrix κ ι K) (B : M.Sub ι) : B.map (s + t) ≤ B.map s ⊔ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [w228837]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

private theorem w605169 (c : K) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) ≤ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [w744018]
  exact Submodule.smul_mem _ c ⟨x, hx, rfl⟩

private theorem v359029 {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) = B.map t :=
  le_antisymm (w605169 c t B) (by simpa [smul_smul, inv_mul_cancel₀ hc] using w605169 c⁻¹ (c • t) B)

private theorem w855890 {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) :
    v663963 (c • t) (⊥ : M.Sub κ) = v663963 t ⊥ := by
  ext x
  simp only [v205885, w744018, v254729, Submodule.mem_bot, smul_eq_zero, hc, false_or]

private theorem v138734 (s : Finset J) (t : J → Matrix κ ι K) (B : M.Sub ι) {D : M.Sub κ}
    (h : ∀ j ∈ s, B.map (t j) ≤ D) : B.map (∑ j ∈ s, t j) ≤ D := by
  refine Finset.sum_induction _ (fun t => B.map t ≤ D) (fun _ _ h₁ h₂ => ?_) (by simp) h
  exact (v047842 _ _ _).trans (sup_le h₁ h₂)
end Maps

variable {e e' e'' : ℕ}

def v814383 (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (w165934 (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem v011502 (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (w165934 (X ^ i) e e') ≤ B) : v814383 A e' ≤ B :=
  iSup_le fun i => h i (by omega)

theorem w982685 {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (w165934 p e e') ≤ v814383 A e' := by
  have hmul : w165934 p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • w165934 (X ^ i) e e' := by
    ext r j
    simp only [w165934, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_mul, finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, coeff_C_mul]
  rw [hmul]
  refine v138734 _ _ _ fun i hi => (w605169 _ _ _).trans ?_
  exact le_iSup_of_le (⟨i, by simp at hi; omega⟩ : Fin (e' - e + 1)) le_rfl

theorem w517660 (A : M.Sub (Fin e)) : v814383 A e = A := by
  refine le_antisymm (v011502 le_rfl fun i hi => ?_) ?_
  · obtain rfl : i = 0 := by omega
    rw [pow_zero, w672041, v747052.Sub.v117787]
  · simpa [w672041] using w982685 (A := A) (p := 1) (e' := e) (by simp)

theorem w902203 (e e' : ℕ) : v814383 (⊥ : M.Sub (Fin e)) e' = ⊥ :=
  bot_unique (iSup_le fun _ => (v747052.Sub.v985778 _).le)

theorem v199028 {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : v814383 A e' ≤ v814383 B e' :=
  iSup_mono fun _ => v747052.Sub.v146988 _ h

theorem w945189 {a : w889322 M} (ha : a.v813164) (he : e ≤ e') : v814383 (a e) e' ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  exact v011502 he fun i hi => w337181 ha e d i (by omega)

theorem v991562 (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (v814383 A e').map (w165934 q e' e'') ≤ v814383 A e'' := by
  rw [v814383, w322504.v818941]
  refine iSup_le fun i => ?_
  have hi : (X ^ (i : ℕ) : K[X]).natDegree + e ≤ e' := by rw [natDegree_X_pow]; omega
  rw [v747052.Sub.v708928, w250377 q hi]
  have := natDegree_mul_le (p := q) (q := X ^ (i : ℕ))
  exact w982685 (by omega)

theorem w859094 (he : e ≤ e') (w681963 : e' ≤ e'') : v814383 A e'' ≤ v814383 (v814383 A e') e'' := by
  refine v011502 (he.trans w681963) fun i hi => ?_
  obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ : ∃ i₁ i₂, i = i₂ + i₁ ∧ i₁ + e ≤ e' ∧ i₂ + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  have h₁' : (X ^ i₁ : K[X]).natDegree + e ≤ e' := by rwa [natDegree_X_pow]
  have h₂' : (X ^ i₂ : K[X]).natDegree + e' ≤ e'' := by rwa [natDegree_X_pow]
  rw [pow_add, ← w250377 _ h₁', ← v747052.Sub.v708928]
  exact (v747052.Sub.v146988 _ (w982685 h₁')).trans (w982685 h₂')

theorem w402342 {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (v814383 A e').map (w781849 p e') = A.map (w781849 p e) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  have w795580 : ∀ i ≤ d, (X ^ i : K[X]).natDegree ≤ d := fun i hi => by rwa [natDegree_X_pow]
  refine le_antisymm ?_ ?_
  · rw [v814383, w322504.v818941]
    refine iSup_le fun i => ?_
    rw [v747052.Sub.v708928, w591810 p (w795580 i (by omega)) rfl]
    exact w605169 _ _ _
  · obtain ⟨j, hj, w713276⟩ := w620798 hp d
    rw [← v359029 w713276, ← w591810 p (w795580 j hj) rfl, ← v747052.Sub.v708928]
    exact v747052.Sub.v146988 _ (w982685 (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem w590410 (j : ℕ) : v814383 A (e + j + 1) ≤
    (v814383 A (e + j)).map (w271316 (g 0 0) (g 0 1) (e + j)) ⊔ A.map (w165934 (w881701 g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine v011502 (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, w598021⟩ := w616728 hg (n := j) (p := X ^ i) (by rw [natDegree_X_pow]; omega)
  rw [w598021, w540075, w203071]
  refine (v047842 _ _ _).trans (sup_le_sup ?_ (w605169 _ _ _))
  have hu' : u.natDegree + e ≤ e + j := by omega
  rw [← w250377 _ hu' (e + j + 1), ← v747052.Sub.v708928, w132857]
  exact v747052.Sub.v146988 _ (w982685 hu')

theorem w377594 (n : ℕ) :
    v663963 (w165934 (w881701 g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (w271316 (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (w271316 (g 0 0) (g 0 1) e) := by
  have hz : ((-g 0 1, g 0 0) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have hr : ∀ k, (⊤ : M.Sub (Fin k)).map (w271316 (g 0 0) (g 0 1) k) = v663963 (w781849 (-g 0 1, g 0 0) (k + 1)) ⊥ := by
    intro k
    rw [w599708 hz]
    simp
  have w573381 : w175413.val (-g 0 1, g 0 0) n (w881701 g 1 ^ n) = g.det ^ n := by
    rw [w175413.w994723, Matrix.det_fin_two]; dsimp only; ring
  rw [hr, hr, v915491, w591810 _ (w175413.w628479 g 1 n) (by omega), w573381,
    w855890 (pow_ne_zero n hg)]

private theorem w816921 {k n : ℕ} (hk : k = e + n) {f : Fin (e + 1) → M.W} {f₁ : Fin k → M.W}
    (h : v089970 M.W (w165934 (w881701 g 1 ^ n) (e + 1) (k + 1)) f = v089970 M.W (w271316 (g 0 0) (g 0 1) k) f₁) :
    ∃ f₂, v089970 M.W (w271316 (g 0 0) (g 0 1) e) f₂ = f := by
  subst hk
  obtain ⟨f₂, -, hf₂⟩ := w377594 hg n ⟨f₁, trivial, h.symm⟩
  exact ⟨f₂, hf₂⟩

theorem w522458 {a : w889322 M} (ha : a.v813164) (sat : w046221 a (w881701 g 1) 1) (e j : ℕ) :
    v814383 (a e) (e + j + 1) ⊓ (a (e + j)).map (w271316 (g 0 0) (g 0 1) (e + j)) ≤
      (v814383 (a e) (e + j)).map (w271316 (g 0 0) (g 0 1) (e + j)) := by
  refine (inf_le_inf_right _ (w590410 hg (A := a e) j)).trans ?_
  rw [sup_inf_assoc_of_le _ (v747052.Sub.v146988 _ (w945189 ha (Nat.le_add_right e j)))]
  refine sup_le le_rfl ?_
  rintro _ ⟨⟨f, -, rfl⟩, f₁, hmem, hy⟩
  refine ⟨f₁, ?_, hy⟩
  have hl : ((g 0 0, g 0 1) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have inj : ∀ {k : ℕ}, Function.Injective (v089970 M.W (w271316 (g 0 0) (g 0 1) k)) := by
    intro k x y h
    have hm : x - y ∈ (v663963 (w271316 (g 0 0) (g 0 1) k) (⊥ : M.Sub _)).1 := by
      rw [v205885, map_sub, h, sub_self]; exact zero_mem _
    rwa [w151658.w974448 hl, v254729, Submodule.mem_bot, sub_eq_zero] at hm
  cases e with
  | zero =>
    obtain rfl : f₁ = 0 := inj (by rw [hy, Subsingleton.elim f 0, map_zero, map_zero])
    exact zero_mem _
  | succ e₀ =>
    obtain ⟨f₂, rfl⟩ := w816921 hg (e := e₀) (k := e₀ + 1 + j) (n := j + 1) (by omega) hy.symm
    have h1 : (C (g 0 0) * X + C (g 0 1)).natDegree + e₀ ≤ e₀ + 1 := by
      have := w949625 (g 0 0) (g 0 1); omega
    have h2 : (w881701 g 1 ^ (j + 1)).natDegree + e₀ ≤ e₀ + 1 + j := by
      have := w175413.w628479 g 1 (j + 1); omega
    have h3 : (w881701 g 1).natDegree + e₀ ≤ e₀ + 1 := by
      have := w175413.w429412 g 1; omega
    have h4 : (w881701 g 1 ^ j).natDegree + (e₀ + 1) ≤ e₀ + 1 + j := by
      have := w175413.w628479 g 1 j; omega
    have w841431 : w165934 (w881701 g 1 ^ (j + 1)) (e₀ + 1) (e₀ + 1 + j + 1) * w271316 (g 0 0) (g 0 1) e₀ =
        w271316 (g 0 0) (g 0 1) (e₀ + 1 + j) * w165934 (w881701 g 1 ^ (j + 1)) e₀ (e₀ + 1 + j) := by
      rw [w132857, w132857, w250377 _ h1, w250377 _ h2, mul_comm (w881701 g 1 ^ (j + 1))]
    have hf₁ : f₁ = v089970 M.W (w165934 (w881701 g 1 ^ j) (e₀ + 1) (e₀ + 1 + j))
        (v089970 M.W (w165934 (w881701 g 1) e₀ (e₀ + 1)) f₂) := by
      rw [w240270, w250377 _ h3, ← pow_succ]
      exact inj (by rw [hy, w240270, w240270, w841431])
    rw [hf₁] at hmem ⊢
    have w455385 : v089970 M.W (w165934 (w881701 g 1) e₀ (e₀ + 1)) f₂ ∈ (a (e₀ + 1)).1 := by
      rwa [← (sat.pow j).comap_eq (e₀ + 1) (e₀ + 1 + j) rfl]
    exact w982685 (A := a (e₀ + 1)) h4 ⟨_, w455385, rfl⟩
end Pair

end w327440
end w904492
end w357961
