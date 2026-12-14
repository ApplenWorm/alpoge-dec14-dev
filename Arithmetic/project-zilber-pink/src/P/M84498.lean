import P.M74516
import P.M06656
import P.M67266
import P.M06449
import P.M20682

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w749787
open w581521 w581521.w063846 Matrix w581521.L w581521.w926680 w581521.w926680.U w581521.w569026.w544176 Submodule
open NormedSpace (exp)
open scoped w581521.N.w931005
variable {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : w295602 D.n ℝ} {q : ℚ}

theorem v817048 (c : ad D.L ℝ z * w343542 φ = 0) (x : w295602 H.n ℝ) : exp (ad D.L ℝ (w343542 φ *ᵥ x)) *ᵥ z = z := funext fun i => by
  have e : ad D.L ℝ (w343542 φ *ᵥ x) *ᵥ z = 0 := by rw [w605519, mulVec_mulVec, c, zero_mulVec, neg_zero]
  have : _ * _ = _ * _ := v136111 (w109292 (replicateCol (Fin 1) z)) (A := ad D.L ℝ (w343542 φ *ᵥ x)) (B := 0)
    (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun e i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact congrFun (congrFun this i) 0
theorem v385319 (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ad D.L ℝ z * w343542 φ = 0) (k : φᵀ * w825663 D.L ℚ * φ = q • w825663 H.L ℚ)
    (y u : w295602 H.n ℝ) : 𝐐[D, w343542 φ *ᵥ y + z] (w343542 φ *ᵥ u) (w343542 φ *ᵥ u) = q * 𝐐[H, y] u u := by
  have t : w178655 D.L (w343542 φ *ᵥ y + z) * w343542 φ = w343542 φ * w178655 H.L y :=
    w190283 w883966 (w102928 _ (w393643 (by rw [w512220, Matrix.add_mul, v451631 a, c, add_zero])))
  have k' : (w343542 φ)ᵀ * w825663 D.L ℝ * w343542 φ = (q : ℝ) • w825663 H.L ℝ := by
    rw [← w569026.w449706.w219879, ← w569026.w449706.w219879, show (w343542 φ)ᵀ = w343542 φᵀ from rfl, ← w932100, ← w932100, k, w569026.w449706.w088065]
  show -((w343542 φ *ᵥ u) ⬝ᵥ w825663 D.L ℝ *ᵥ w178655 D.L _ *ᵥ w343542 φ *ᵥ u) = q * -(u ⬝ᵥ w825663 H.L ℝ *ᵥ w178655 H.L y *ᵥ u)
  rw [w555077 t, ← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k', smul_mulVec, dotProduct_smul,
    smul_eq_mul, mul_neg]

theorem w620623 {F : ℕ → ℕ} (g : w265480 F) (w293067 : w883958 F) : w050361 (w733626 F) := fun H D φ z M R w352859 w563522 w942729 lv sq az hm w062855 m0 => by
  obtain ⟨q, w433707⟩ := w529163 H D φ w942729 hm
  have hq := fun i j => K.w891315.w085240 R _ (K.w891315.w174985 (Rat.castHom ℂ) (sq i j))
  choose k hk using fun i j => Nat.dvd_factorial (φ i j).den_pos ((hq i j).2.2.2.2.2.2 (φ i j) rfl).1
  obtain ⟨A, hA, w427540⟩ : ∃ A : Matrix (Fin D.n) (Fin H.n) ℤ, (∀ i j, (A i j : ℚ) = R.factorial * φ i j) ∧
      ∀ i j, |A i j| ≤ (R.factorial * R : ℕ) := ⟨of fun i j => k i j * (φ i j).num, fun i j => by
    rw [of_apply, hk i j]; push_cast; rw [← Rat.den_mul_eq_num]; ring, fun i j => by
    rw [of_apply, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hk i j).symm)))
      ((hq i j).2.2.2.2.2.2 (φ i j) rfl).2 (abs_nonneg _) (Nat.cast_nonneg _)⟩
  have d0 : (R.factorial : ℚ) ≠ 0 := by positivity
  have w377109 : A.map (Int.castRingHom ℚ) = (R.factorial : ℚ) • φ := Matrix.ext hA
  have w642562 : A.map (Int.cast : ℤ → ℝ) = (R.factorial : ℝ) • w343542 φ := Matrix.ext fun i j => by
    show ((A i j : ℤ) : ℝ) = R.factorial * (φ i j : ℝ)
    exact_mod_cast hA i j
  obtain ⟨a, w925231, a1, a2⟩ := w595371 (M := R * (R * (R.factorial * R))) (Set.range fun (p : Fin D.n × Fin H.n) i => (D.L.c i * A) p.1 p.2) (by
    rintro _ ⟨p, rfl⟩ i
    show |∑ l, D.L.c i p.1 l * A l p.2| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R : ℤ) * (R.factorial * R : ℕ)) fun l _ =>
      (abs_mul _ _).trans_le (mul_le_mul (w563522.2.1.2 ..) (w427540 ..) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ w563522.2.1.1) w563522.2.1.1
  have e : ∀ (t : w295602 D.n ℚ) (p : Fin D.n × Fin H.n), ∑ i, ((D.L.c i * A) p.1 p.2 : ℤ) * t i = R.factorial * (ad D.L ℚ t * φ) p.1 p.2 :=
    fun t p => by
      rw [ad, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, hA, Matrix.map_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
  simp only [Set.forall_mem_range, e, mul_eq_zero_iff_left d0] at a1 a2
  replace a1 : ∀ j, ad D.L ℝ (w283547 (a j)) * w343542 φ = 0 := fun j => by
    rw [w283547, w691207, ← w932100]
    exact Matrix.ext fun i l => (congrArg Rat.cast (a1 j (i, l))).trans Rat.cast_zero
  replace hq := fun i j => (hq i j).1
  clear hk k e hA sq w942729
  have n1 : R + 1 ≤ F R := (w399838.N.w180749 (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have w570428 : R.factorial * R ≤ F R := (w399838.N.w180749 (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have w074350 : (2 * (R * (R * (R * (R.factorial * R)))) + 1) ^ 2 ^ R ≤ F R := (w399838.N.w180749 (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have w809400 : (2 * F R ^ (1 + ((23 + 1) * F R + (23 + 1) + 2) + 1) + 1) ^ ((R + R + R) * R) ≤ w733626 F R :=
    have := w399838.N.v081207 g; w399838.N.w180749 (F := F) (k := 99) (R := R) _
  have w293067 := (w293067 D R w563522).1
  generalize F R = b at n1 w570428 w074350 w809400 w293067
  have w774495 : 65536 ≤ R := w563522.1
  have w354734 := w563522.2.1.1
  have w123713 := w352859.2.1.1
  have t : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have r1 : (R : ℝ) + 1 ≤ b ^ 1 := by rw [pow_one]; exact_mod_cast n1
  have al : ∀ {n} {y : w295602 n ℝ}, w436018 ℝ R y → w144611 b 1 y := fun {n y} h i =>
    ((Complex.norm_real (y i)).ge.trans (K.w891315.w085240 R _ (K.w891315.w174985 Complex.ofRealHom (h (i, ())))).1).trans r1
  have w965372 : ∀ {v : w295602 D.n ℤ} {c : ℕ}, c ≤ b → (∀ i, |v i| ≤ c) → 𝐐[D, w343542 φ *ᵥ H.y₀ + z] (w283547 v) (w283547 v) ≤ b ^ (23 + 1) := fun l h =>
    w477336 (by exact_mod_cast (by omega : D.n ≤ b)) t (fun i j k => le_trans (by exact_mod_cast (w563522.2.1.2 i j k).trans (lt_add_one _).le) r1)
      (fun i => (abs_add_le _ _).trans (w533347 (i := 3) t (v409239 (i := 1) (j := 1) (by exact_mod_cast (by omega : H.n ≤ b)) (u := w343542 φ i)
        (fun j => ((Complex.norm_ratCast (φ i j)).ge.trans (hq i j)).trans r1) (al w352859.2.2)) ((al az i).trans (w487574 t (by norm_num)))))
      fun i => by rw [w660928, pow_one]; exact_mod_cast (h i).trans (Nat.cast_le.2 l)
  let v : w473129 H.n → Fin H.n ⊕ Fin D.n → w295602 D.n ℤ := fun γ => Sum.elim (fun j => A *ᵥ γ.1 *ᵥ Pi.single j 1) a
  have w569478 : ∀ (γ : w473129 H.n) u, w283547 (A *ᵥ γ.1 *ᵥ u) = w343542 φ *ᵥ w656176 ℝ γ *ᵥ ((R.factorial : ℝ) • w283547 u) := fun γ u => by
    rw [w454314, w454314, w642562, smul_mulVec, mulVec_smul, mulVec_smul]
  have key : ∀ γ : H.w499190 3, ∃ δ ∈ D.w499190 3, ∀ s, w144611 b (1 + ((23 + 1) * b + (23 + 1) + 2) + 1) (w283547 (δ.1 *ᵥ v γ s)) := fun γ => by
    have w425014 := w314604 γ.2
    obtain ⟨w, -, hw, -⟩ := w581521.w926680.A.w224524 w964983.P.w350410 (w425014.2 _ w964983.P.w350410)
    have G := w445618 D (w343542 φ *ᵥ w)
    have x1 : w343542 φ *ᵥ w656176 ℝ γ.1 *ᵥ H.y₀ + z = exp (ad D.L ℝ (w343542 φ *ᵥ w)) *ᵥ (w343542 φ *ᵥ H.y₀ + z) := by
      rw [mulVec_add, v817048 w062855, w555077 (show exp (ad D.L ℝ (w343542 φ *ᵥ w)) * w343542 φ = w343542 φ * exp (ad H.L ℝ w) from
        v136111 (w109292 (w343542 φ)) (v451631 hm w)), hw]
    refine w427780 (x := w343542 φ *ᵥ w656176 ℝ γ.1 *ᵥ H.y₀ + z) w293067 (by omega) t _ (x1 ▸ G.2 _ m0) (fun s => ?_) (add_mem ?_ ?_)
    · rcases s with j | j
      · have := w965372 (v := A *ᵥ (1 : w473129 H.n).1 *ᵥ Pi.single j 1) w570428 fun i => by
          rw [Units.val_one, one_mulVec, mulVec_single_one]; exact w427540 i j
        rw [w569478, w533388, one_mulVec, v385319 hm w062855 w433707, ← w187285 w425014.1, ← v385319 hm w062855 w433707, ← w569478] at this
        exact this
      · have := w965372 w074350 (w925231 j)
        rw [← w187285 G.1, ← x1, v817048 (a1 j)] at this
        exact this
    · rw [show H.y₀ = ∑ j, (H.y₀ j / R.factorial) • ((R.factorial : ℝ) • w283547 (Pi.single j 1)) from funext fun i => by
        simp [Finset.sum_apply, Pi.single_apply, R.factorial_ne_zero], mulVec_sum, mulVec_sum]
      exact sum_mem fun j _ => by
        rw [mulVec_smul (w656176 ℝ γ.1), mulVec_smul (w343542 φ), ← w569478]; exact smul_mem _ _ (subset_span ⟨.inl j, rfl⟩)
    refine (w934931 (U := w581521.N.w931005.w582664 (span ℝ (Set.range fun s => w283547 (v γ s))))).2 (fun _ => id) (w990276.2 fun f => ?_)
    obtain ⟨c, hc⟩ := a2 (f ∘ z) fun p => by
      have := congrFun (w194913 (L := D.L) f z (φ *ᵥ Pi.single p.2 1)) p.1
      rw [← w506176, mulVec_mulVec, w062855, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero f)
    rw [hc]
    exact sum_mem fun j _ => smul_mem _ _ (show w283547 (a j) ∈ span ℝ (Set.range fun s => w283547 (v γ s)) from subset_span ⟨.inr j, rfl⟩)
  choose δ d1 d2 using key
  let Γ : Subgroup (w473129 H.n) :=
    { carrier := {γ ∈ H.w499190 3 | ∃ γ' ∈ D.w499190 M, w430843 γ' * φ = φ * w430843 γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → w430843 γ' *ᵥ t = t}
      mul_mem' := fun ⟨m, _, a, e, f⟩ ⟨m', _, a', e', f'⟩ => ⟨mul_mem m m', _, mul_mem a a', w569026.w449706.w304916 e e', fun t c =>
        (congrArg (· *ᵥ t) (w283727 _ _)).trans ((mulVec_mulVec ..).symm.trans ((congrArg _ (f' t c)).trans (f t c)))⟩
      one_mem' := ⟨one_mem _, 1, one_mem _, by simp [w430843], fun t _ => by simp [w430843]⟩
      inv_mem' := fun ⟨m, γ', a, e, f⟩ => ⟨inv_mem m, _, inv_mem a, w569026.w449706.w062832 e, fun t c => (congrArg _ (f t c).symm).trans
        ((mulVec_mulVec ..).trans ((congrArg (· *ᵥ t) (w619373 γ').2).trans (one_mulVec t)))⟩ }
  obtain ⟨w674330, w399631⟩ := w581521.w926680.R.v498322 Γ (H.w499190 3) (b ^ (1 + ((23 + 1) * b + (23 + 1) + 2) + 1))
    (fun γ (p : ((Fin H.n ⊕ Fin D.n) ⊕ Fin D.n) × Fin D.n) => p.1.elim (fun s => (δ γ).1 *ᵥ v γ s) (fun i j => (δ γ).1 i j % M) p.2) (by
      rintro γ ⟨s | i, j⟩
      · rw [Nat.cast_pow]; exact (congrArg abs (w660928 _ j)).ge.trans (d2 γ s j)
      have M0 : (0 : ℤ) < M := Nat.cast_pos.2 lv.1
      have := (abs_of_nonneg (Int.emod_nonneg ((δ γ).1 i j) M0.ne')).trans_le ((Int.emod_lt_of_pos _ M0).le.trans
        (Nat.cast_le.2 ((lv.2.2.trans (by omega : R ≤ b)).trans (Nat.le_self_pow (Nat.succ_ne_zero (1 + ((23 + 1) * b + (23 + 1) + 2))) b))))
      exact_mod_cast this) fun γ γ' h => by
      have h1 : ∀ s, ((δ γ)⁻¹ * δ γ').1 *ᵥ v γ' s = v γ s := fun s => by
        rw [Units.val_mul, ← mulVec_mulVec, ← show (δ γ).1 *ᵥ v γ s = (δ γ').1 *ᵥ v γ' s from funext fun j => congrFun h (.inl s, j),
          mulVec_mulVec, (δ γ).inv_mul, one_mulVec]
      refine ⟨mul_mem γ.2 (inv_mem γ'.2), (δ γ)⁻¹ * δ γ', ((w229411 D M).1 _).2 ⟨(((w229411 D 3).1 _).1
        (mul_mem (inv_mem (d1 γ)) (d1 γ'))).1, fun i j => ?_⟩, ?_, fun t c => ?_⟩
      · rw [Units.val_mul, ← (δ γ).inv_mul, ← mul_sub, Matrix.mul_apply]
        exact Finset.dvd_sum fun l _ => (Int.ModEq.dvd (show (δ γ).1 l j % M = (δ γ').1 l j % M from congrFun h (.inr l, j))).mul_left _
      · generalize (δ γ)⁻¹ * δ γ' = ε at h1
        have h2 : ε.1 * A * γ'.1.1 = A * γ.1.1 := ext_of_mulVec_single fun j => by
          rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact h1 (.inl j)
        have h3 : ε.1 * A = A * (γ.1 * γ'.1⁻¹).1 := by
          rw [Units.val_mul, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, γ'.1.mul_inv, Matrix.mul_one]
        have : (ε.1 * A).map (Int.castRingHom ℚ) = (A * (γ.1 * γ'.1⁻¹).1).map (Int.castRingHom ℚ) := by rw [h3]
        rw [Matrix.map_mul, Matrix.map_mul, w377109, Matrix.mul_smul, Matrix.smul_mul] at this
        exact smul_right_injective _ d0 this
      obtain ⟨c, rfl⟩ := a2 t fun p => by rw [c]; rfl
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => (mulVec_smul ..).trans (congrArg _ (funext fun i => ?_))
      exact ((Int.castRingHom ℚ).map_mulVec _ (a j) i).symm.trans (congrArg Int.cast (congrFun (h1 (.inr j)) i))
  refine ⟨Γ, ⟨fun _ m => m.1, w674330, w399631.trans (le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_) w809400)⟩, fun _ m => m.2⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul (by omega) w354734

end w399838.w561525.w749787
