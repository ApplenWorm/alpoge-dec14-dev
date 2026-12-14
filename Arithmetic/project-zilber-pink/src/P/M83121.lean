import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w710869
open Matrix Polynomial Finset Function

theorem w375114 (n : ℕ) : ∃ c : ℕ, ∀ (R V : Type) [Fintype R] [AddCommGroup V] [Module ℚ V] (r : R → R → R → Prop) (l : R → V),
    Fintype.card R ≤ n → Injective l → (∀ a b d, r a b d → l d = l a + l b) →
    ∃ ν : R → Fin (4 * c + 1), Injective ν ∧ ∀ a b d, r a b d → ν d + 2 * c = ν a + ν b := by
  let Q := fun (x : Set (Fin n) × (Fin n → Fin n → Fin n → Prop)) (ν : Fin n → ℤ) =>
    Set.InjOn ν x.1 ∧ ∀ a b d, x.2 a b d → ν d = ν a + ν b
  obtain ⟨c, hc⟩ := Finite.exists_le fun x : _ × Fin n => (Classical.epsilon (Q x.1) x.2).natAbs
  refine ⟨c, fun R V _ _ _ r l k i a => ?_⟩
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (k.trans_eq (Fintype.card_fin n).symm)
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (fun x : {x : R × R // x.1 ≠ x.2} => l x.1.1 - l x.1.2)
    fun x => sub_ne_zero.2 (i.ne x.2)
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun b => f (l b)
  choose μ hμ using hm
  obtain ⟨w087246, w105579⟩ := Classical.epsilon_spec (p := Q (Set.range e, fun x y z => ∃ a b d, r a b d ∧ e a = x ∧ e b = y ∧ e d = z))
    ⟨extend e μ 0, by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
      rw [e.injective.extend_apply, e.injective.extend_apply] at h
      exact congrArg e (by_contra fun z => hf ⟨(a, b), z⟩ (by
        rw [map_sub, sub_eq_zero]
        exact smul_right_injective _ (nonZeroDivisors.coe_ne_zero m) ((hμ a).symm.trans ((congrArg _ h).trans (hμ b))))), by
      rintro _ _ _ ⟨x, y, z, h, rfl, rfl, rfl⟩
      simp only [e.injective.extend_apply]
      exact (algebraMap ℤ ℚ).injective_int (by rw [map_add, hμ, hμ, hμ, a _ _ _ h, map_add, smul_add])⟩
  replace hc := fun b => hc ((Set.range e, fun x y z => ∃ a b d, r a b d ∧ e a = x ∧ e b = y ∧ e d = z), e b)
  dsimp only at hc
  generalize Classical.epsilon (Q _) = ν at w087246 w105579 hc
  refine ⟨fun b => ⟨(ν (e b) + 2 * c).toNat, by have := hc b; omega⟩, fun x y h => e.injective (w087246 ⟨x, rfl⟩ ⟨y, rfl⟩ ?_), fun x y z h => ?_⟩
  · have := hc x; have := hc y; have := congrArg Fin.val h
    simp only at *; omega
  · have := hc x; have := hc y; have := hc z; have := w105579 _ _ _ ⟨x, y, z, h, rfl, rfl, rfl⟩
    simp only at *; omega
theorem w025910 {P : ℂ[X]} (h : P ≠ 0) {k : ℕ} (d : P.natDegree ≤ k) : {z : ℕ | P.eval (z : ℂ) = 0}.encard ≤ k :=
  (Set.encard_le_encard_of_injOn (f := Nat.cast) (t := (P.roots.toFinset : Set ℂ)) (fun z m => by simpa [h] using m)
    Nat.cast_injective.injOn).trans (by
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans d))
theorem v121985 {u f g : ℂ[X]} {r : ℂ} {i j : ℕ} (u0 : u ≠ 0) (h : u.eval r = 0) (a : f.eval r ≠ 0) (b : g.eval r ≠ 0)
    (e : u ^ i * f = u ^ j * g) : i = j := by
  wlog l : i < j generalizing i j f g
  · exact (not_lt.1 l).eq_or_lt.elim Eq.symm fun l => (this b a e.symm l).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  rw [add_assoc, pow_add, mul_assoc] at e
  exact (a (by rw [mul_left_cancel₀ (pow_ne_zero _ u0) e]; simp [h])).elim
theorem w232453 {ι : Type} [Fintype ι] {f : ι → ℂ[X]} {k N : ℕ} (h : ∀ i, (f i).natDegree ≤ k) (c : Fintype.card ι ≤ N) :
    (∏ i, f i).natDegree ≤ N * k :=
  (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => h i).trans (Nat.mul_le_mul_right _ c))
theorem w079254 {ι : Type} [Fintype ι] {f : ι → ℂ} {Z : ℝ} {N : ℕ} (z : 1 ≤ Z) (h : ∀ i, ‖f i‖ ≤ Z) (c : Fintype.card ι ≤ N) :
    ‖∏ i, f i‖ ≤ Z ^ N := by
  rw [norm_prod]
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h i).trans ((prod_const Z).trans_le (pow_le_pow_right₀ z c))
variable {R : Finset ℂ} (hR : ∀ σ : ℂ ≃+* ℂ, ∀ b ∈ R, σ b ∈ R)
  (fx : ∀ a : ℂ, (∀ σ : ℂ ≃+* ℂ, σ a = a) → IsIntegral ℤ a → ∃ k : ℤ, a = k)
def Eqv (x : R → ℂ) : Prop := ∀ (σ : ℂ ≃+* ℂ) (b b' : R), σ b = b' → σ (x b) = x b'
include hR
theorem v639631 (σ : ℂ ≃+* ℂ) : ∃ ε : R ≃ R, ∀ b : R, σ b = ε b := ⟨.ofBijective (fun b => ⟨σ b, hR σ b b.2⟩)
  (Finite.injective_iff_bijective.1 fun _ _ h => Subtype.ext (σ.injective (congrArg Subtype.val h))), fun _ => rfl⟩
include fx
theorem w739387 {n k : ℕ} {Z : ℝ} (z : 1 ≤ Z) (c : R.card ≤ k) {δ : Matrix (Fin n) (Fin n) ℂ}
    (ev : ∀ P : ℂ[X], (∀ b ∈ R, P.eval b = 0) → aeval δ P = 0) {x : ℂ[X]} (e : Eqv fun b : R => x.eval b.1)
    (i : Injective fun b : R => x.eval b.1) (h : ∀ b ∈ R, IsIntegral ℤ (x.eval b) ∧ ‖x.eval b‖ ≤ Z) : ∃ Δ : ℕ, 0 < Δ ∧
      Δ ≤ (2 * Z) ^ (k * k) ∧ ∀ (d : ℕ) (y : ℂ[X]), (∀ i j, IsIntegral ℤ (d * aeval δ x i j)) → (∀ b ∈ R, IsIntegral ℤ (y.eval b)) →
        ∀ i j, IsIntegral ℤ (d ^ R.card * Δ * aeval δ y i j) := by
  classical
  let D := fun a : R => ∏ b : R, if b = a then 1 else x.eval a.1 - x.eval b.1
  let A := (integralClosure ℤ ℂ).toSubring
  have c' := (Fintype.card_coe R).trans_le c
  have w951392 : ∀ a, D a ∈ A := fun a => prod_mem fun b _ => by
    split_ifs; exacts [one_mem _, sub_mem (h a a.2).1 (h b b.2).1]
  obtain ⟨Δ, hΔ⟩ := fx (∏ a, D a) (fun σ => by
    obtain ⟨ε, hε⟩ := v639631 hR σ
    rw [map_prod]
    refine Fintype.prod_equiv ε _ _ fun a => (map_prod σ _ _).trans (Fintype.prod_equiv ε _ _ fun b => ?_)
    rw [apply_ite σ, map_one, map_sub, e σ _ _ (hε a), e σ _ _ (hε b)]
    exact if_congr ε.injective.eq_iff.symm rfl rfl) (prod_mem (S := A) fun a _ => w951392 a)
  refine ⟨Δ.natAbs, Int.natAbs_pos.2 (Int.cast_ne_zero.1 (hΔ.symm.trans_ne (prod_ne_zero_iff.2 fun a _ => prod_ne_zero_iff.2 fun b _ => ?_))), ?_,
    fun d y hx hy i j => ?_⟩
  · split_ifs with k; exacts [one_ne_zero, sub_ne_zero.2 (i.ne k).symm]
  · rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, ← hΔ, pow_mul]
    refine w079254 (one_le_pow₀ (by linarith)) (fun a => w079254 (by linarith) (fun b => ?_) c') c'
    split_ifs
    exacts [norm_one.trans_le (by linarith), (norm_sub_le _ _).trans (by linarith [(h a a.2).2, (h b b.2).2])]
  let S := (A.matrix (n := Fin n)).comap (aeval (R := ℂ) δ).toRingHom
  have s1 : ∀ a ∈ A, C a ∈ S := fun a m i j => by
    change aeval δ (C a) i j ∈ A
    rw [aeval_C, algebraMap_matrix_apply]; split_ifs; exacts [m, zero_mem _]
  have s2 : C (d : ℂ) * x ∈ S := fun i j => by
    change aeval δ _ i j ∈ A
    rw [C_mul', map_smul]; exact hx i j
  have w624511 : ∑ a : R, C (y.eval a.1 * ∏ b ∈ univ.erase a, D b) * ∏ b : R, (if b = a then C (d : ℂ) else C (d : ℂ) * x - C (d * x.eval b.1)) ∈ S :=
    sum_mem fun a _ => mul_mem (s1 _ (mul_mem (hy a a.2) (prod_mem fun b _ => w951392 b))) (prod_mem fun b _ => by
      split_ifs; exacts [s1 _ (natCast_mem _ _), sub_mem s2 (s1 _ (mul_mem (natCast_mem _ _) (h b b.2).1))])
  have := w624511 i j
  change aeval δ _ i j ∈ A at this
  rw [sub_eq_zero.1 ((map_sub _ _ (C (d ^ R.card * Δ : ℂ) * y)).symm.trans (ev _ fun b m => ?_)), C_mul', map_smul] at this
  · rw [Nat.cast_natAbs]
    rcases abs_choice Δ with k | k <;> rw [k]
    exacts [this, by rw [Int.cast_neg, mul_neg, neg_mul]; exact neg_mem this]
  rw [eval_sub, eval_finsetSum, sum_eq_single ⟨b, m⟩ (fun a _ k => ?_) (by simp), sub_eq_zero, eval_mul, eval_mul, eval_C, eval_C, ← hΔ,
    ← mul_prod_erase _ D (mem_univ ⟨b, m⟩), eval_prod, ← Fintype.card_coe, ← card_univ, ← prod_const, ← mul_assoc, ← prod_mul_distrib,
    prod_congr (rfl : univ = univ) (g := fun a : R => (d : ℂ) * if a = ⟨b, m⟩ then 1 else x.eval b - x.eval a.1) fun a _ => by
      split_ifs <;> simp [mul_sub]]
  · ring
  · rw [eval_mul, eval_prod, prod_eq_zero (mem_univ ⟨b, m⟩) (by simp [k.symm]), mul_zero]
omit hR in
theorem w002935 (n : ℕ) : ∃ c : ℕ, ∀ (R : Finset ℂ) (m : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V] (l : R → V), R.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, ∀ b ∈ R, σ b ∈ R) → 0 < m → (∀ b ∈ R, ‖b‖ = 1 ∧ IsIntegral ℤ (m * b)) → Injective l →
    (∀ a b d : R, d.1 = a * b → l d = l a + l b) → ∃ (θ : ℕ → R → ℂ) (F : ℕ → ℕ), ∀ z, 2 ≤ z → 0 < F z ∧ (F z).Coprime z ∧
      F z ≤ (z * m) ^ c ∧ Eqv (θ z) ∧ (∀ a b d : R, d.1 = a * b → θ z d = θ z a * θ z b) ∧ (∀ b, θ z b ≠ 0 ∧
        ∀ x, x = θ z b ∨ x = (θ z b)⁻¹ → IsIntegral ℤ (F z * x) ∧ ‖F z * x‖ ≤ (z * m) ^ c) ∧
      {z' | 2 ≤ z' ∧ ∃ b b', b ≠ b' ∧ θ z' b * θ z b' = θ z' b' * θ z b}.encard ≤ c := by
  classical
  obtain ⟨c, hc⟩ := w375114 n
  generalize w513829 : (4 * c + 1) ^ n = J
  generalize hK : n * (J * (4 * c) + 1) ^ (4 * c) + 1 = K
  refine ⟨(K + 1) * (4 * c) * J + n * (n * (J * (4 * c))), fun R m V _ _ l k hR m0 h i a => ?_⟩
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
  have w043592 : ∀ e z, 2 ≤ z → (∀ ν, e ν ≤ 4 * c) → ‖G e z‖ ≤ (z * m) ^ ((K + 1) * (4 * c) * J + n * (n * (J * (4 * c)))) := fun e z w020316 he => by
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
  refine (Set.encard_le_encard ?_).trans (w025910 (P := ∏ b, ∏ b', if b = b' then 1 else P b b' - P b' b)
    (prod_ne_zero_iff.2 fun b _ => prod_ne_zero_iff.2 fun b' _ => ?_) ((w232453 (fun b => w232453 (fun b' => ?_) k') k').trans le_add_self))
  · rintro y ⟨y2, b, b', ne, e⟩
    rw [div_mul_div_comm, div_mul_div_comm, div_left_inj' (mul_ne_zero (w085608 y y2) (w085608 z w020316))] at e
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
    refine fun e => ne (w366876.2.1 (Fin.ext (v121985 (u := 1 + C (ℓ w366876) * X) (fun e => by simpa using congrArg (·.eval 0) e) (by simp [w702372])
      (this b b') (this b' b) ?_)))
    rw [← mul_assoc, ← mul_assoc, mul_prod_erase _ (fun ν : I => (1 + C (ℓ ν) * X) ^ (ν.1 b).1) (mem_univ _),
      mul_prod_erase _ (fun ν : I => (1 + C (ℓ ν) * X) ^ (ν.1 b').1) (mem_univ _)]
    exact sub_eq_zero.1 e
  · split_ifs; exacts [natDegree_one.trans_le (Nat.zero_le _), (natDegree_sub_le _ _).trans (max_le (w237790 _ _) (w237790 _ _))]

end w581521.w710869
