import P.M12200

set_option autoImplicit false
noncomputable section
open w399838.w958190 (w175595 v516306 v799669)
namespace w581521.w710869
open Matrix Polynomial Finset Function
theorem w678976 (fx : ∀ a : ℂ, (∀ σ : ℂ ≃+* ℂ, σ a = a) → IsIntegral ℤ a → ∃ k : ℤ, a = k) (n κ : ℕ) (w269957 : 0 < κ) : ∀ (R : Finset ℂ) (m : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V] (l : R → V), R.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, ∀ b ∈ R, σ b ∈ R) → 0 < m → (∀ b ∈ R, ‖b‖ = 1 ∧ IsIntegral ℤ (m * b)) → Injective l →
    (∀ a b d : R, d.1 = a * b → l d = l a + l b) → ∃ (θ : ℕ → R → ℂ) (F : ℕ → ℕ), ∀ z, 2 ≤ z → 0 < F z ∧ (F z).Coprime z ∧
      F z ≤ (z * m) ^ v516306 n κ ∧ Eqv (θ z) ∧ (∀ a b d : R, d.1 = a * b → θ z d = θ z a * θ z b) ∧ (∀ b, θ z b ≠ 0 ∧
        ∀ x, x = θ z b ∨ x = (θ z b)⁻¹ → IsIntegral ℤ (F z * x) ∧ ‖F z * x‖ ≤ (z * m) ^ v516306 n κ) ∧
      {z' | 2 ≤ z' ∧ ∃ b b', b ≠ b' ∧ (θ z' b * θ z b') ^ κ = (θ z' b' * θ z b) ^ κ}.encard ≤ v516306 n κ := by
  classical
  have hc := w399838.w607228.w837570 n
  unfold v516306 w175595
  generalize w399838.w607228.K n = c at hc ⊢
  generalize w513829 : (4 * c + 1) ^ n = J
  generalize hK : n * (J * (4 * c) + 1) ^ (4 * c) + 1 = K
  intro R m V _ _ l k hR m0 h i a
  have k' := (Fintype.card_coe R).trans_le k
  let I := {ν : R → Fin (4 * c + 1) // Injective ν ∧ ∀ a b d : R, d.1 = a * b → ν d + 2 * c = ν a + ν b}
  obtain ⟨w366876⟩ : Nonempty I := nonempty_subtype.2 (hc R V _ l k' i a)
  have w151872 : Fintype.card I ≤ J := (Fintype.card_subtype_le _).trans (by
    rw [Fintype.card_fun, Fintype.card_fin, ← w513829]; exact Nat.pow_le_pow_right (by omega) k')
  let L := fun ν : I => ∑ b : R, monomial (ν.1 b) (m * b : ℂ)
  have w277002 : ∀ b : R, (m * b : ℂ) ≠ 0 := fun b => mul_ne_zero (Nat.cast_ne_zero.2 m0.ne') (norm_ne_zero_iff.1 ((h b b.2).1 ▸ one_ne_zero))
  have co : ∀ (ν : I) b, (L ν).coeff (ν.1 b) = m * b := fun ν b => by
    rw [finsetSum_coeff, sum_eq_single b (fun a _ k => coeff_monomial_of_ne _ (Fin.val_ne_of_ne (ν.2.1.ne k).symm)) (by simp), coeff_monomial_same]
  have w444354 : ∀ ν, (L ν).natDegree ≤ 4 * c := fun ν => natDegree_sum_le_of_forall_le _ _ fun b _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (ν.1 b).2)
  obtain ⟨β, hβ⟩ : ∃ β : Fin (J * (4 * c) + 1), R → ∀ ν, (if ν = w366876 then L w366876 else L ν - L w366876).eval (β.1 : ℂ) ≠ 0 := by
    by_contra! z
    obtain ⟨b, -⟩ := z 0
    obtain ⟨ν, -, e⟩ := prod_eq_zero_iff.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero (∏ ν, if ν = w366876 then L w366876 else L ν - L w366876)
      (Nat.cast_injective.comp Fin.val_injective) (fun β => let ⟨_, ν, e⟩ := z β; (eval_prod _ _ _).trans (prod_eq_zero (mem_univ ν) e))
      ((Nat.lt_succ_of_le (w232453 (fun ν => by split_ifs; exacts [w444354 _, (natDegree_sub_le _ _).trans (max_le (w444354 _) (w444354 _))]) w151872)).trans_eq
        (Fintype.card_fin _).symm))
    split_ifs at e with k
    · exact w277002 b (by rw [← co w366876, e, coeff_zero])
    refine k (Subtype.ext (funext fun b => ?_))
    have e1 := co w366876 b
    rw [← sub_eq_zero.1 e] at e1
    obtain ⟨a, -, e2⟩ := exists_ne_zero_of_sum_ne_zero (((finsetSum_coeff _ _ _).symm.trans e1).trans_ne (w277002 b))
    have w694113 : (w366876.1 b : ℕ) = ν.1 a := by_contra fun k => e2 (coeff_monomial_of_ne _ k)
    rw [w694113, co] at e1
    exact Fin.ext (Subtype.ext (mul_left_cancel₀ (Nat.cast_ne_zero.2 m0.ne') e1) ▸ w694113.symm)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : I → ℂ, ∀ ν, ℓ ν = (L ν).eval (β.1 : ℂ) := ⟨_, fun _ => rfl⟩
  have l1 : ∀ ν, ℓ ν = ∑ b : R, (m * b : ℂ) * (β.1 : ℂ) ^ (ν.1 b).1 := fun ν => by simp only [hℓ, L, eval_finsetSum, eval_monomial]
  let A := (integralClosure ℤ ℂ).toSubring
  have w624500 : ∀ ν, ℓ ν ∈ A := fun ν => l1 ν ▸ sum_mem fun b _ => mul_mem (h b b.2).2 (pow_mem (natCast_mem _ _) _)
  let G := fun (e : I → ℕ) (z : ℕ) => ∏ ν, (1 + ℓ ν * z) ^ e ν
  have w882648 : ∀ e z, G e z ∈ A := fun e z => prod_mem fun ν _ => pow_mem (add_mem (one_mem _) (mul_mem (w624500 ν) (natCast_mem _ _))) _
  have mG : ∀ e e' z, G e z * G e' z = G (e + e') z := fun e e' z => by simp only [G, ← prod_mul_distrib, ← pow_add, Pi.add_apply]
  have w043592 : ∀ e z, 2 ≤ z → (∀ ν, e ν ≤ 4 * c) → ‖G e z‖ ≤ (z * m) ^ ((K + 1) * (4 * c) * J + n * (n * (κ * (J * (4 * c))))) := fun e z w020316 he => by
    have w209388 : (2 : ℝ) ≤ z * m := by exact_mod_cast w020316.trans (Nat.le_mul_of_pos_right _ m0)
    have w617143 : (1 : ℝ) ≤ z * m := by linarith
    refine le_trans ?_ (pow_le_pow_right₀ w617143 le_self_add)
    rw [pow_mul, pow_mul]
    refine w079254 (one_le_pow₀ (one_le_pow₀ w617143)) (fun ν => (norm_pow _ _).trans_le ((pow_le_pow_left₀ (norm_nonneg _) ?_ _).trans
      (pow_le_pow_right₀ (one_le_pow₀ w617143) (he ν)))) w151872
    have h1 : ‖ℓ ν‖ ≤ ((K : ℝ) - 1) * m := by
      rw [l1, ← hK, Nat.cast_succ, add_sub_cancel_right, Nat.cast_mul, mul_assoc]
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ => ?_).trans ((nsmul_eq_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k') (by positivity))))
      rw [norm_mul, norm_mul, (h b b.2).1, mul_one, norm_pow, Complex.norm_natCast, Complex.norm_natCast, mul_comm]
      exact_mod_cast Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left β.2.le _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (ν.1 b).2)))
    have h2 : (K : ℝ) ≤ (z * m) ^ K := (by exact_mod_cast Nat.lt_two_pow_self.le : (K : ℝ) ≤ 2 ^ K).trans (pow_le_pow_left₀ two_pos.le w209388 _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_natCast, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) z), mul_le_mul_of_nonneg_right h2 (zero_le_one.trans w617143)]
  have w659517 : ∀ (σ : ℂ ≃+* ℂ), ∃ τ : I → I, (∀ ν (b b' : R), σ b = b' → (τ ν).1 b = ν.1 b') ∧ ∀ e z, σ (G e z) = G (e ∘ τ) z := fun σ => by
    obtain ⟨ε, hε⟩ := v639631 hR σ
    let τ := fun ν : I => (⟨ν.1 ∘ ε, ν.2.1.comp ε.injective, fun a b d e => ν.2.2 _ _ _ (by rw [← hε, ← hε, ← hε, e, map_mul])⟩ : I)
    refine ⟨τ, fun ν b b' e => congrArg ν.1 (Subtype.ext ((hε b).symm.trans e)), fun e z => (map_prod σ _ _).trans (Fintype.prod_bijective τ
      (Finite.injective_iff_bijective.1 fun _ _ k => Subtype.ext (ε.surjective.injective_comp_right (congrArg Subtype.val k))) _ _
        fun ν => ?_).symm⟩
    simp only [map_pow, map_add, map_mul, map_one, map_natCast, l1, map_sum, hε]
    rw [← ε.sum_comp]; rfl
  have : ∀ z : ℕ, 2 ≤ z → ∃ F : ℕ, 0 < F ∧ F.Coprime z ∧ F = G (fun _ => 2 * c) z ∧ ∀ e, G e z ≠ 0 := fun z w020316 => by
    have z0 : (z : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    obtain ⟨t, w109547, ht⟩ : ∃ t ∈ A, G 1 z = 1 + t * z := prod_induction _ (fun x => ∃ t ∈ A, x = 1 + t * z) (by
      rintro _ _ ⟨s, a, rfl⟩ ⟨t, b, rfl⟩
      exact ⟨s + t + s * t * z, add_mem (add_mem a b) (mul_mem (mul_mem a b) (natCast_mem _ _)), by ring⟩) ⟨0, zero_mem _, by simp⟩
      fun ν _ => ⟨_, w624500 ν, pow_one _⟩
    obtain ⟨t, rfl⟩ := fx t (fun σ => by
      obtain ⟨τ, -, e⟩ := w659517 σ
      have : σ (G 1 z) = G 1 z := e 1 z
      rw [ht, map_add, map_one, map_mul, map_natCast] at this
      exact mul_right_cancel₀ z0 (add_left_cancel this)) w109547
    have c1 : (1 + t * z).natAbs.Coprime z := Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_one_left.add_mul_right_left t)
    have c2 : (1 + t * z).natAbs ≠ 0 := fun e => by rw [e, Nat.coprime_zero_left] at c1; omega
    refine ⟨_, pow_pos c2.bot_lt (2 * c), c1.pow_left _, ?_, fun e => prod_ne_zero_iff.2 fun ν m => pow_ne_zero _ (pow_one (1 + ℓ ν * z) ▸
      prod_ne_zero_iff.1 (ht.trans_ne (by exact_mod_cast Int.natAbs_ne_zero.1 c2)) ν m)⟩
    rw [← Int.cast_natCast, Nat.cast_pow, pow_mul, Int.natAbs_sq, ← pow_mul]
    push_cast
    rw [← ht]
    simp only [G, ← prod_pow, Pi.one_apply, pow_one]
  choose! F f1 f2 w207706 w816711 using this
  refine ⟨fun z b => G (fun ν => ν.1 b) z / F z, F, fun z w020316 => ?_⟩
  have w085608 : ∀ z, 2 ≤ z → (F z : ℂ) ≠ 0 := fun z w020316 => Nat.cast_ne_zero.2 (f1 z w020316).ne'
  refine ⟨f1 z w020316, f2 z w020316, ?_, fun σ b b' e => ?_, fun a b d e => ?_, fun b => ⟨div_ne_zero (w816711 z w020316 _) (w085608 z w020316), ?_⟩, ?_⟩
  · have := w043592 _ z w020316 fun _ => show 2 * c ≤ 4 * c by omega
    rw [← w207706 z w020316, Complex.norm_natCast] at this
    exact_mod_cast this
  · obtain ⟨τ, a, k⟩ := w659517 σ
    rw [map_div₀, map_natCast, k]
    exact congrArg (G · z / F z) (funext fun ν => congrArg Fin.val (a ν b b' e))
  · rw [div_mul_div_comm, mG, ← div_div, ← show (fun ν : I => (ν.1 d).1) + (fun _ => 2 * c) = _ + _ from funext fun ν => ν.2.2 a b d e,
      ← mG, ← w207706 z w020316, mul_div_cancel_right₀ _ (w085608 z w020316)]
  · rintro _ (rfl | rfl)
    · rw [mul_div_cancel₀ _ (w085608 z w020316)]
      exact ⟨w882648 _ _, w043592 _ z w020316 fun ν => Nat.le_of_lt_succ (ν.1 b).2⟩
    · rw [inv_div, ← mul_div_assoc, w207706 z w020316, mG, (div_eq_iff (w816711 z w020316 _)).2 (((mG (fun ν => 4 * c - ν.1 b) _ z).trans
        (congrArg (G · z) (funext fun ν => by have := (ν.1 b).2; simp only [Pi.add_apply]; omega))).symm)]
      exact ⟨w882648 _ _, w043592 _ z w020316 fun ν => Nat.sub_le _ _⟩
  let P := fun b b' : R => (∏ ν, (1 + C (ℓ ν) * X) ^ (ν.1 b).1) * C (G (fun ν => ν.1 b') z)
  have w237790 : ∀ b b', (P b b').natDegree ≤ J * (4 * c) := fun b b' => (natDegree_mul_C_le _ _).trans (w232453 (fun ν =>
    (natDegree_pow_le_of_le (m := 1) _ (by compute_degree)).trans (by have := (ν.1 b).2; omega)) w151872)
  refine (Set.encard_le_encard ?_).trans (w025910 (P := ∏ b, ∏ b', if b = b' then 1 else P b b' ^ κ - P b' b ^ κ)
    (prod_ne_zero_iff.2 fun b _ => prod_ne_zero_iff.2 fun b' _ => ?_) ((w232453 (fun b => w232453 (fun b' => ?_) k') k').trans le_add_self))
  · rintro y ⟨y2, b, b', ne, e⟩
    rw [div_mul_div_comm, div_mul_div_comm, div_pow, div_pow, div_left_inj' (pow_ne_zero _ (mul_ne_zero (w085608 y y2) (w085608 z w020316)))] at e
    refine (eval_prod _ _ _).trans (prod_eq_zero (mem_univ b) ((eval_prod _ _ _).trans (prod_eq_zero (mem_univ b') ?_)))
    simpa [ne, P, eval_prod, sub_eq_zero] using e
  · split_ifs with ne
    · exact one_ne_zero
    have w702372 : ℓ w366876 ≠ 0 := by simpa [hℓ] using hβ b w366876
    have : ∀ b b' : R, ((∏ ν ∈ univ.erase w366876, (1 + C (ℓ ν) * X) ^ (ν.1 b).1) * C (G (fun ν => ν.1 b') z)).eval (-(ℓ w366876)⁻¹) ≠ 0 := fun b b' => by
      rw [eval_mul, eval_C, eval_prod]
      refine mul_ne_zero (prod_ne_zero_iff.2 fun ν m => (eval_pow _).trans_ne (pow_ne_zero _ fun e => hβ b ν ?_)) (w816711 z w020316 _)
      rw [if_neg (ne_of_mem_erase m), eval_sub, ← hℓ, ← hℓ]
      simp only [eval_add, eval_one, eval_mul, eval_C, eval_X] at e
      field_simp at e
      linear_combination -e
    refine fun e => ne (w366876.2.1 (Fin.ext (Nat.eq_of_mul_eq_mul_right w269957 (v121985 (u := 1 + C (ℓ w366876) * X) (fun e => by simpa using congrArg (·.eval 0) e) (by simp [w702372])
      ((eval_pow κ).trans_ne (pow_ne_zero _ (this b b'))) ((eval_pow κ).trans_ne (pow_ne_zero _ (this b' b))) ?_))))
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_assoc, ← mul_assoc, mul_prod_erase _ (fun ν : I => (1 + C (ℓ ν) * X) ^ (ν.1 b).1) (mem_univ _),
      mul_prod_erase _ (fun ν : I => (1 + C (ℓ ν) * X) ^ (ν.1 b').1) (mem_univ _)]
    exact sub_eq_zero.1 e
  · split_ifs; exacts [natDegree_one.trans_le (Nat.zero_le _), (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le_of_le κ (w237790 _ _)) (natDegree_pow_le_of_le κ (w237790 _ _)))]

end w581521.w710869
namespace w581521.w380013.w710869
open Matrix Polynomial
open L (w954675)
open w692049 (v080436 w277309 w962158)
open w851932 (w022064 w937951)
theorem w654367 (n κ : ℕ) (w269957 : 0 < κ) : ∀ (p m B Q : ℕ) (δ : w427199 n ℚ), (minpoly ℚ δ).Separable → w851932.w153377 3 δ 1 → 0 < m → 0 < B → 2 ≤ Q →
    (∀ b ∈ w816339 δ, ‖b‖ = 1 ∧ IsIntegral ℤ (m * b)) → (∀ (s : Finset ℕ) (x : ℕ → (w427199 n ℚ)ˣ) (F : ℕ → ℕ),
      (∀ i ∈ s, (0 < F i ∧ ∃ P, w851932.w068089 (w022064 δ) P ∧ (x i).1 = aeval δ P) ∧ (F i : ℚ) • (x i).1 ∈ w806074 δ ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ w806074 δ) → B < s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∀ q : w661628 p, ¬ q.1.1 ∣ F i * F j → w153377 q 1 (w705934 p ((x i ^ κ)⁻¹ * x j ^ κ)).1) →
    ∃ F Δ : ℕ, 0 < F ∧ F.Coprime Q ∧ F ≤ (Q * B * m) ^ v799669 n κ ∧ 0 < Δ ∧ Δ ≤ (Q * B * m) ^ v799669 n κ ∧
      ∀ q : w661628 p, ¬ q.1.1 ∣ F → ∀ o ∈ w806074 δ, w153377 q 1 ((Δ : w119390 p) • w342685 p o) := by
  have w002935 := w581521.w710869.w678976 v817048 n κ w269957
  unfold v799669
  generalize v516306 n κ = c at w002935 ⊢
  intro p m B Q δ s w915672 m0 w858269 w565278 h cn
  obtain ⟨V, _, _, l, l1, w079641⟩ := w221963 w915672
  have w229224 : (w816339 δ).card ≤ n := (Set.ncard_eq_toFinset_card _ _).symm.trans_le ((ncard_rootSet_le _ _).trans
    ((natDegree_le_of_dvd δ.minpoly_dvd_charpoly δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))))
  have hR := fun (σ : ℂ ≃+* ℂ) b (m : b ∈ w816339 δ) => w566685.2 (w851932.v482624 σ (w566685.1 m))
  obtain ⟨θ, F, f⟩ := w002935 _ m V l w229224 hR m0 h l1 w079641
  have w020316 : ∀ i, 2 ≤ Q * (i + 1) := fun i => w565278.trans (Nat.le_mul_of_pos_right _ i.succ_pos)
  choose f1 f2 w207706 w816711 w337210 w182488 w544219 using fun i => f _ (w020316 i)
  choose P hP using fun i => w597172 (w816711 i)
  choose x P' x1 w838305 w862646 using fun i => v791575 s (w816711 i) (fun b => (w182488 i b).1) (hP i)
  let r := fun i j => ∃ b b', b ≠ b' ∧ (θ (Q * (i + 1)) b * θ (Q * (j + 1)) b') ^ κ = (θ (Q * (i + 1)) b' * θ (Q * (j + 1)) b) ^ κ
  obtain ⟨i, m768693, j, w353001, w962180, k⟩ : ∃ i ∈ Finset.range (B * (2 * c + 1) + 1), ∃ j ∈ Finset.range (B * (2 * c + 1) + 1), ¬ r i j ∧
      ∀ q : w661628 p, ¬ q.1.1 ∣ F (Q * (i + 1)) * F (Q * (j + 1)) → w153377 q 1 (w705934 p ((x i ^ κ)⁻¹ * x j ^ κ)).1 := by_contra fun no => by
    have d : ∀ j, {i | r i j}.encard ≤ c := fun j => (w544219 j).trans' (Set.encard_le_encard_of_injOn (f := fun i => Q * (i + 1))
      (fun i m => ⟨w020316 i, m⟩) fun _ _ _ _ e => Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega) e))
    have := w581521.w710869.v255836 (Finset.range (B * (2 * c + 1) + 1)) r (B := B) (fun t w684822 l =>
      let ⟨i, a, j, b, c, d⟩ := cn t x _ (fun i _ => ⟨⟨f1 i, _, fun a m => ⟨(hP i ⟨a, w566685.2 m⟩).trans_ne (w182488 i _).1, fun b m' m'' =>
        (hP i ⟨_, w566685.2 m''⟩).trans ((w337210 i ⟨a, w566685.2 m⟩ ⟨b, w566685.2 m'⟩ _ rfl).trans (by rw [← hP, ← hP]))⟩, x1 i⟩,
        x1 i ▸ w438876 fun b => ((w182488 i b).2 _ (.inl (hP i b))).1, w838305 i ▸ w438876 fun b => ((w182488 i b).2 _ (.inr (w862646 i b))).1⟩) l
      ⟨i, a, j, b, c, by_contra fun w962180 => no ⟨i, w684822 a, j, w684822 b, w962180, d⟩⟩) fun j _ => ⟨(d j).trans' (Set.encard_le_encard fun _ m => m.2),
        (d j).trans' (Set.encard_le_encard fun _ ⟨_, b, b', a, e⟩ => ⟨b', b, a.symm, by rw [mul_comm, e, mul_comm]⟩)⟩
    rw [Finset.card_range] at this
    omega
  have w468464 : 2 ≤ Q * B * m := w565278.trans ((Nat.le_mul_of_pos_right _ w858269).trans (Nat.le_mul_of_pos_right _ m0))
  have w236842 : ∀ i ∈ Finset.range (B * (2 * c + 1) + 1), (Q * (i + 1) * m) ^ c ≤ (Q * B * m) ^ ((2 * c + 3) * c) := fun i m768693 => by
    rw [pow_mul, pow_succ]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.lt_pow_self w468464).le)) _
    rw [show (2 * c + 2) * (Q * B * m) = Q * (B * (2 * c + 1) + B) * m by ring]
    have := Finset.mem_range.1 m768693
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  generalize Q * B * m = Y at w468464 w236842
  have w590009 : (1 : ℝ) ≤ Y := by exact_mod_cast one_le_two.trans w468464
  have e : ∀ b : w816339 δ, (((((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)) ^ κ).map (algebraMap ℚ ℂ)).eval b.1 =
      (F (Q * (i + 1)) * (θ (Q * (i + 1)) b)⁻¹ * (F (Q * (j + 1)) * θ (Q * (j + 1)) b)) ^ κ := fun b => by
    rw [eval_map_algebraMap, map_pow, map_smul, map_mul, w862646, hP, Rat.smul_def, Rat.cast_natCast, Nat.cast_mul, mul_mul_mul_comm]
  obtain ⟨Δ, d0, d1, d2⟩ := w581521.w710869.w739387 hR v817048 (Z := Y ^ ((2 * c + 3) * c * 2 * κ)) (one_le_pow₀ w590009) w229224 (w934739 s)
    (x := ((((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)) ^ κ).map (algebraMap ℚ ℂ))
    (fun σ a b e => by simp only [eval_map_algebraMap]; rw [w851932.w468006, e]) (fun a b k => by_contra fun ne => w962180 ⟨a, b, ne, by
      have k := (e a).symm.trans (k.trans (e b))
      have := (w182488 i a).1; have := (w182488 i b).1; have := Nat.cast_ne_zero (R := ℂ).2 (f1 i).ne'; have := Nat.cast_ne_zero (R := ℂ).2 (f1 j).ne'
      replace k := congrArg (· * (θ (Q * (i + 1)) a * θ (Q * (i + 1)) b / (F (Q * (i + 1)) * F (Q * (j + 1)))) ^ κ) k
      simp only [← mul_pow] at k
      convert k.symm using 2 <;> field_simp⟩) fun b m => by
      obtain ⟨a1, a2⟩ := (w182488 i ⟨b, m⟩).2 _ (.inr rfl)
      obtain ⟨w747348, w583709⟩ := (w182488 j ⟨b, m⟩).2 _ (.inl rfl)
      rw [e ⟨b, m⟩, norm_pow, norm_mul, pow_mul, pow_mul, pow_two]
      exact ⟨(a1.mul w747348).pow κ, pow_le_pow_left₀ (by positivity) (mul_le_mul (a2.trans (by exact_mod_cast w236842 i m768693)) (w583709.trans (by exact_mod_cast w236842 j w353001)) (norm_nonneg _) (by positivity)) κ⟩
  refine ⟨_, Δ, mul_pos (f1 i) (f1 j), (f2 i).coprime_mul_right_right.mul_left (f2 j).coprime_mul_right_right,
    (Nat.mul_le_mul ((w207706 i).trans (w236842 i m768693)) ((w207706 j).trans (w236842 j w353001))).trans ((pow_add _ _ _).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (le_trans (by have := Nat.le_mul_of_pos_right ((2 * c + 3) * c * 2) w269957; omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))), d0, ?_, ?_⟩
  · refine (show Δ ≤ (2 * Y ^ ((2 * c + 3) * c * 2 * κ)) ^ (n * n) by exact_mod_cast d1).trans ?_
    rw [pow_mul _ (_ + 1), pow_succ' Y]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ w468464) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
  rintro q hq _ ⟨y, hy, rfl⟩
  obtain ⟨d, A, -, a, b⟩ := w876982 {q} one_pos (α := ((x i ^ κ)⁻¹ * x j ^ κ).1) (by rintro _ rfl; rw [Nat.cast_one, norm_one]; exact k _ hq)
  rw [Nat.cast_one, one_smul, Units.val_mul, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, x1, w838305, ← map_pow, ← map_pow,
    ← map_mul, ← mul_pow] at b
  have := d2 d (y.map (algebraMap ℚ ℂ)) (fun u v => by
    have := congrArg (fun z : ℚ => (z : ℂ)) (congrFun₂ b u v)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, w277309, Matrix.map_apply, Rat.cast_intCast] at this
    rw [w504572, _root_.smul_pow, ← Nat.cast_pow, map_smul, w933418.v083616, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, mul_left_comm, this, Rat.cast_natCast]
    exact (isIntegral_natCast _).mul (isIntegral_intCast _)) fun b m => eval_map_algebraMap y b ▸ Submonoid.mem_iInf.1 hy ⟨b, m⟩
  choose Z w512847 using fun u v => w479204 (a := Δ * ((d ^ (w816339 δ).card : ℕ) * aeval δ y u v)) (by
    convert this u v using 1
    rw [w504572, w933418.v083616, Matrix.map_apply]; push_cast; ring)
  exact w466087 (fun k => a q rfl (q.1.2.dvd_of_dvd_pow k)) ⟨.of Z, Matrix.ext w512847⟩

end w581521.w380013.w710869
