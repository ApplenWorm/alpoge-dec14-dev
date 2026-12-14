module
public import P.M15149

@[expose] public section

noncomputable section
namespace w387988.w530595
open Polynomial Real Height w439130.V.w618655 w290334

namespace w797994

theorem w150423 {G : ℕ → ℕ} (zero : w830581 G) {n d d' N : ℕ} {J : ℝ} (w513829 : 1 ≤ J)
    (hd : d ≤ n) (hd' : d' ≤ n) (hN : N = 2 * n ^ 2 + 1) (w : Fin N → Fin 2 → ℤ)
    (w976717 : ∀ i k, |(w i k : ℝ)| ≤ exp J) {i₀ i₁ : Fin N} {pr w343542 : ℚ[X]} (hpr : pr.natDegree ≤ d)
    (hqr : w343542.natDegree ≤ d') (τ : Fin N → ℚ) (hp : ∀ i, pr.eval (τ i) = w i 0)
    (hq : ∀ i, w343542.eval (τ i) = w i 1) (h0 : τ i₀ = 0) (h1 : τ i₁ = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : w937576 d d' N → F), v915932 (w215121 d d' N w i₀ i₁) u ∧
      ∀ v, logHeight₁ (u v) ≤ G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) := by
  have w767044 : 0 ≤ J + log (n + 2) := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    linarith
  have w622170 : exp (J + log (n + 2)) = exp J * (n + 2) := by rw [exp_add, exp_log (by positivity)]
  set u₀ : w937576 d d' N → ℚ := Sum.elim (fun j => pr.coeff j) (Sum.elim (fun j => w343542.coeff j) τ) with w407711
  have w050337 : v915932 (w215121 d d' N w i₀ i₁) (fun v => algebraMap ℚ (AlgebraicClosure ℚ) (u₀ v)) := by
    rw [w834731]
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have h2 := hp i
      rw [eval_eq_sum_range' (n := d + 1) (by omega)] at h2
      simp only [w407711, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => pr.coeff j * τ i ^ j), h2]
      simp
    · have h2 := hq i
      rw [eval_eq_sum_range' (n := d' + 1) (by omega)] at h2
      simp only [w407711, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => w343542.coeff j * τ i ^ j), h2]
      simp
    · simp [w407711, h0]
    · simp [w407711, h1]
  have w807791 : Fintype.card (w937576 d d' N) ≤ 2 * n ^ 2 + 2 * n + 3 := by
    simp only [w937576, Fintype.card_sum, Fintype.card_fin]
    omega
  have w692249 : ∀ f ∈ w215121 d d' N w i₀ i₁, v686540 (2 * n ^ 2 + 2 * n + 3) (J + log (n + 2)) f := by
    refine w527934 (by omega) (fun i k => ?_) ?_
    · have hmax : ((max d d' + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : max d d' + 1 ≤ n + 1)
      have w939195 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [w622170]
      push_cast at hmax ⊢
      nlinarith [w976717 i k]
    · have w939195 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [w622170]
      nlinarith
  obtain ⟨F, w768789, w197135, u, -, w191572, w774704⟩ := zero _ _ _ _ w807791 w767044 w692249 ⟨_, w050337⟩
  exact ⟨F, w768789, w197135, u, w191572, w774704⟩

theorem w158781 {F : Type} [Field F] [CharZero F] {n N : ℕ} {P A : ℚ[X][X]} {B p q : ℚ[X]}
    (hPdeg : w387988.w897473.w027929 P n)
    (w270241 : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω), aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y)
    (hp0 : 0 < p.natDegree) (hpn : p.natDegree ≤ n) (w516914 : q.natDegree ≤ n) (hN : 2 * n ^ 2 < N)
    (w : Fin N → Fin 2 → ℤ) (w733756 : Function.Injective w) (hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0)
    (hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0) (i₀ i₁ : Fin N) (u : w937576 p.natDegree q.natDegree N → F)
    (hz : v915932 (w215121 p.natDegree q.natDegree N w i₀ i₁) u) (j : Fin (p.natDegree + 1)) :
    u (Sum.inl j) = algebraMap ℚ F ((p.comp (C (v901826 A B (w i₁) - v901826 A B (w i₀)) * X +
      C (v901826 A B (w i₀)))).coeff j) := by
  rw [w834731] at hz
  obtain ⟨hxF, w726112, w036517, w716333⟩ := hz
  set s : Fin N → ℚ := fun i => v901826 A B (w i) with hs
  set σ : Fin N → F := fun i => u (Sum.inr (Sum.inr i)) with hσ
  set pt : F[X] := ∑ j : Fin (p.natDegree + 1), C (u (Sum.inl j)) * X ^ (j : ℕ) with w167635
  set w020806 : F[X] := ∑ j : Fin (q.natDegree + 1), C (u (Sum.inr (Sum.inl j))) * X ^ (j : ℕ) with hqt
  have w686005 : ∀ m : ℤ, (m : F) = algebraMap ℚ F (m : ℚ) := fun m => by simp
  have w502519 : ∀ i, pt.eval (σ i) = algebraMap ℚ F (w i 0 : ℚ) := fun i => by
    rw [← w686005, ← hxF i]; simp [w167635, eval_finsetSum, hσ]
  have w842316 : ∀ i, w020806.eval (σ i) = algebraMap ℚ F (w i 1 : ℚ) := fun i => by
    rw [← w686005, ← w726112 i]; simp [hqt, eval_finsetSum, hσ]
  have w460497 : Function.Injective σ := by
    intro i j hij
    apply w733756
    funext k
    fin_cases k
    · have h1 := (w502519 i).symm.trans ((congrArg pt.eval hij).trans (w502519 j))
      exact_mod_cast (algebraMap ℚ F).injective h1
    · have h1 := (w842316 i).symm.trans ((congrArg w020806.eval hij).trans (w842316 j))
      exact_mod_cast (algebraMap ℚ F).injective h1
  have w686905 : pt.natDegree ≤ p.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have w824101 : w020806.natDegree ≤ q.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have w000881 : ∀ (r : F) (R : ℚ[X][X]), (aevalAeval pt w020806 R).eval r = aevalAeval (pt.eval r) (w020806.eval r) R :=
    fun r R => by simpa [coe_aeval_eq_eval] using w245586 ((Polynomial.aeval r).restrictScalars ℚ) pt w020806 R
  have w159703 : ∀ (r : F) (R : ℚ[X]), (aeval pt R).eval r = aeval (pt.eval r) R := fun r R => by
    simpa [coe_aeval_eq_eval] using (aeval_algHom_apply ((Polynomial.aeval r).restrictScalars ℚ) pt R).symm
  have hcast : ∀ (x y : ℚ) (R : ℚ[X][X]),
      aevalAeval (algebraMap ℚ F x) (algebraMap ℚ F y) R = algebraMap ℚ F (R.evalEval x y) := fun x y R => by
    rw [← coe_aevalAeval_eq_evalEval]
    exact (w245586 (Algebra.ofId ℚ F) x y R).symm
  have w463814 : aevalAeval pt w020806 P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ w460497 (fun i => ?_) ?_
    · rw [w000881, w502519, w842316, hcast, hw0 i, map_zero]
    · refine (w624438 pt w020806 hPdeg).trans_lt ?_
      have h1 := Nat.mul_le_mul_left n (w686905.trans hpn)
      have h2 := Nat.mul_le_mul_left n (w824101.trans w516914)
      simp only [Fintype.card_fin]
      nlinarith
  have w068587 : aeval pt B ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (σ i₀)) h0
    rw [w159703, w502519, aeval_algebraMap_apply, eval_zero, coe_aeval_eq_eval] at h1
    exact hwB i₀ ((algebraMap ℚ F).injective (h1.trans (map_zero _).symm))
  obtain ⟨t, w038255, htp, -, htA⟩ := w350738 w270241 hp0 w686905 w463814 w068587
  have w292140 : ∀ i, t.eval (σ i) = algebraMap ℚ F (s i) := by
    intro i
    have h1 := congrArg (eval (σ i)) htA
    rw [eval_mul, w159703, w000881, w502519, w842316, hcast, aeval_algebraMap_apply, coe_aeval_eq_eval] at h1
    rw [hs]
    simp only [v901826, map_div₀]
    exact eq_div_of_mul_eq (by simpa using hwB i) h1
  have w846707 : t.coeff 0 = algebraMap ℚ F (s i₀) := by
    have h1 := w292140 i₀
    rw [eq_X_add_C_of_natDegree_le_one w038255] at h1
    simpa [hσ, w036517] using h1
  have w833424 : t.coeff 1 = algebraMap ℚ F (s i₁ - s i₀) := by
    have h1 := w292140 i₁
    rw [eq_X_add_C_of_natDegree_le_one w038255] at h1
    simp only [hσ, w716333, eval_add, eval_mul, eval_C, eval_X, mul_one] at h1
    rw [map_sub, ← h1, w846707]
    ring
  have w146208 : t = (C (s i₁ - s i₀) * X + C (s i₀)).map (algebraMap ℚ F) := by
    rw [eq_X_add_C_of_natDegree_le_one w038255, w846707, w833424]
    simp [Polynomial.map_add, Polynomial.map_mul]
  have w646035 : pt = (p.comp (C (s i₁ - s i₀) * X + C (s i₀))).map (algebraMap ℚ F) := by
    rw [← htp, w146208, Polynomial.map_comp, ← w265057]
  have hc : pt.coeff j = u (Sum.inl j) := by
    rw [w167635, finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [coeff_C_mul_X_pow]
      split_ifs with h'
      · exact absurd (Fin.ext h'.symm) hb
      · rfl
    · simp
  rw [← hc, w646035, coeff_map]

theorem w448669 {n : ℕ} {d J Γ G' H x : ℝ} {k : ℤ} (hH : H = Γ * (1 + (J + log (n + 2)))) (w513829 : 1 ≤ J)
    (hd : d ≤ n) (hΓ : 1 ≤ Γ) (hG : (n + 5) ^ 2 * Γ ≤ G') (hx : |x| ≤ exp J)
    (hk : |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|)) : |(k : ℝ)| ≤ exp (G' * J) := by
  have w939195 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hsum : d + 1 + |x| ≤ exp (J + log (n + 2)) := by
    rw [exp_add, exp_log (by positivity)]
    have hnz : (0 : ℝ) ≤ n := by positivity
    nlinarith
  calc |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|) := hk
    _ ≤ exp ((d + 4) * H) * exp (J + log (n + 2)) := mul_le_mul_of_nonneg_left hsum (exp_pos _).le
    _ = exp ((d + 4) * H + (J + log (n + 2))) := (exp_add _ _).symm
    _ ≤ exp (G' * J) := exp_le_exp.2 (by rw [hH]; exact w988879 w513829 hd hΓ hG)

theorem w022792 {G' : ℕ → ℕ} {n : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (hT₀ : T₀ ⊆ T)
    (hcard : T.card ≤ G' n * T₀.card) {pr w343542 : ℚ[X]} (hpr : pr.natDegree ≤ G' n) (hqr : w343542.natDegree ≤ G' n)
    (τ : (Fin 2 → ℤ) → ℚ) (hτ : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ w343542.eval (τ z) = z 1) {a : ℤ} (ha : a ≠ 0)
    (hk : ∀ z ∈ T₀, ∃ k : ℤ, (k : ℚ) = a * τ z ∧ |(k : ℝ)| ≤ exp (G' n * J)) :
    ∃ (p : Fin 2 → ℚ[X]) (T' : Finset (Fin 2 → ℤ)), T' ⊆ T ∧ T.card ≤ G' n * T'.card ∧
      (∀ i, (p i).natDegree ≤ G' n) ∧ ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G' n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i := by
  have w745081 : (C ((a : ℚ)⁻¹) * X).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le ((a : ℚ)⁻¹) 1
  refine ⟨![pr.comp (C ((a : ℚ)⁻¹) * X), w343542.comp (C ((a : ℚ)⁻¹) * X)], T₀, hT₀, hcard, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hpr w745081).trans (by simp))
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hqr w745081).trans (by simp))
  · intro z hz
    obtain ⟨k, w649193, w777486⟩ := hk z hz
    refine ⟨k, w777486, ?_⟩
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hka : (a : ℚ)⁻¹ * k = τ z := by rw [w649193, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
    intro i
    fin_cases i
    · simp [eval_comp, hka, (hτ z hz).1]
    · simp [eval_comp, hka, (hτ z hz).2]

end w797994

open w797994 in
theorem w514432 (G G' : ℕ → ℕ) (hG : w439130.V.w618655.Lift G G') (zero : w830581 G) : w797994 G' := by
  intro n J P T w513829 w022361 hPdeg w512847 w834780
  obtain ⟨A, B, p, q, hB0, w109975, hp0, hpn, w516914, w270241⟩ := w834780
  classical
  obtain ⟨w417284, w568790⟩ := v159485 hG n
  have w412369 : ((n + 5) ^ 2 * G (2 * n ^ 2 + 2 * n + 3) : ℝ) ≤ G' n := by exact_mod_cast w568790
  have w244792 : (1 : ℝ) ≤ G (2 * n ^ 2 + 2 * n + 3) := by exact_mod_cast w417284
  have hn : 1 ≤ n := hp0.trans_le hpn
  have w048693 : 2 * n ^ 2 + 2 * n + 3 ≤ G (2 * n ^ 2 + 2 * n + 3) :=
    le_trans ((Nat.lt_pow_self (by omega : 1 < 2 * n ^ 2 + 2 * n + 3 + 2)).le.trans' (by omega)) (hG.1.2 _)
  have w875819 : (n + 5) ^ 2 * (2 * n ^ 2 + 2 * n + 3) ≤ G' n := le_trans (Nat.mul_le_mul_left _ w048693) w568790
  have w396298 : n * n + 1 ≤ G' n := by nlinarith
  have w579418 : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := fun z hz => (w512847 z hz).2
  set T₀ := T.filter (fun z => B.eval (z 0 : ℚ) ≠ 0) with hT₀
  have hcard : T.card ≤ T₀.card + n * n := by
    have h2 := v133787 w022361 hPdeg.1 hB0 w109975 T w579418
    have h1 : T ⊆ T₀ ∪ T.filter (fun z => B.eval (z 0 : ℚ) = 0) := by
      intro z hz
      by_cases h : B.eval (z 0 : ℚ) = 0 <;> simp [hT₀, hz, h]
    exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (by omega))
  by_cases w740289 : T₀.card ≤ 2 * n ^ 2
  · left
    have h1 : T.card ≤ G' n := by nlinarith
    have h2 : (1 : ℝ) ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
    have h3 : (T.card : ℝ) ≤ G' n := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ G' n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  right
  set N := 2 * n ^ 2 + 1 with hN
  obtain ⟨S, hST, w279961⟩ := Finset.exists_subset_card_eq (show N ≤ T₀.card by omega)
  let e : S ≃ Fin N := S.equivFin.trans (finCongr w279961)
  set w : Fin N → Fin 2 → ℤ := fun i => (e.symm i : Fin 2 → ℤ) with hw
  have w738511 : ∀ i, w i ∈ T₀ := fun i => hST (e.symm i).2
  have w733756 : Function.Injective w := fun i j h => e.symm.injective (Subtype.ext h)
  have hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0 := fun i => w579418 _ (Finset.mem_filter.1 (w738511 i)).1
  have hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0 := fun i => (Finset.mem_filter.1 (w738511 i)).2
  have w360284 : 3 ≤ N := by nlinarith
  set i₀ : Fin N := ⟨0, by omega⟩
  set i₁ : Fin N := ⟨1, by omega⟩
  set s : Fin N → ℚ := fun i => v901826 A B (w i) with hs
  have w221939 : ∀ i, p.eval (s i) = w i 0 ∧ q.eval (s i) = w i 1 := fun i => w768506 w270241 (hw0 i) (hwB i)
  have w265636 : Function.Injective s := by
    intro i j h
    apply w733756
    funext k
    fin_cases k
    · exact_mod_cast (w221939 i).1.symm.trans ((congrArg p.eval h).trans (w221939 j).1)
    · exact_mod_cast (w221939 i).2.symm.trans ((congrArg q.eval h).trans (w221939 j).2)
  have w411156 : s i₁ - s i₀ ≠ 0 := sub_ne_zero.2 (w265636.ne (by simp [i₀, i₁, Fin.ext_iff]))
  set tr : ℚ[X] := C (s i₁ - s i₀) * X + C (s i₀) with w592256
  have w122602 : tr.natDegree = 1 := natDegree_linear w411156
  set pr := p.comp tr with hpr
  set w343542 := q.comp tr with hqr
  have w149129 : pr.natDegree = p.natDegree := by rw [hpr, natDegree_comp, w122602, mul_one]
  have w668429 : w343542.natDegree = q.natDegree := by rw [hqr, natDegree_comp, w122602, mul_one]
  set τ : (Fin 2 → ℤ) → ℚ := fun z => (v901826 A B z - s i₀) / (s i₁ - s i₀) with hτ
  have w059480 : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ w343542.eval (τ z) = z 1 := by
    intro z hz
    have hz' := Finset.mem_filter.1 hz
    have h := w768506 w270241 (w579418 z hz'.1) hz'.2
    have w285409 : tr.eval (τ z) = v901826 A B z := by
      simp only [w592256, hτ, eval_add, eval_mul, eval_C, eval_X]
      field_simp
      ring
    simp only [hpr, hqr, eval_comp, w285409]
    exact h
  have w551961 : τ (w i₀) = 0 := by simp [hτ, s]
  have hτ1 : τ (w i₁) = 1 := by simp only [hτ]; exact div_self w411156
  obtain ⟨F, w768789, w197135, u, w191572, w774704⟩ := w150423 zero w513829 hpn w516914 hN w
    (fun i k => (w512847 (w i) (Finset.mem_filter.1 (w738511 i)).1).1 k) w149129.le w668429.le (fun i => τ (w i))
    (fun i => (w059480 _ (w738511 i)).1) (fun i => (w059480 _ (w738511 i)).2) w551961 hτ1
  set H : ℝ := G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) with hH
  have w152520 : 0 ≤ H := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    positivity
  have w709353 : ∀ j, logHeight₁ (pr.coeff j) ≤ H := by
    intro j
    by_cases hj : j ≤ p.natDegree
    · calc logHeight₁ (pr.coeff j) ≤ logHeight₁ (algebraMap ℚ F (pr.coeff j)) := w765862 _
        _ = logHeight₁ (u (Sum.inl ⟨j, by omega⟩)) := by
          rw [w158781 hPdeg w270241 hp0 hpn w516914 (by omega) w w733756 hw0 hwB i₀ i₁ u w191572]
        _ ≤ H := w774704 _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), logHeight₁_zero]
      exact w152520
  obtain ⟨a, ha, hk⟩ := w377852 pr (by omega) w152520 w709353
  have h1 : 1 ≤ T₀.card := by omega
  refine w022792 (Finset.filter_subset _ _) (by nlinarith) (w149129.le.trans (by nlinarith))
    (w668429.le.trans (by nlinarith)) τ w059480 ha (fun z hz => ?_)
  obtain ⟨k, w649193, w777486⟩ := hk (τ z) (z 0) (w059480 z hz).1
  rw [w149129] at w777486
  exact ⟨k, w649193, w448669 hH w513829 (by exact_mod_cast hpn) w244792 w412369 ((w512847 z (Finset.mem_filter.1 hz).1).1 0) w777486⟩

end w387988.w530595
