import P.M46262
import P.M88099
import P.M22192
import P.M22272

set_option autoImplicit false
noncomputable section
namespace w810138.w292825
open Matrix Complex w810138.w047994
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open w810138.w527224 w810138.w557246

theorem w081948 (l1 : v804937) (w285968 : w129794) (w924829 : w311857) (w497427 : w973823) (w811016 : w753698) (c0 : v458626) (g2 : w645496.v511044) (w731638 : w645496.w792351)
    (w002667 : w645496.w914779) : w800042 :=
  fun _ _ _ _ _ _ _ mk h4 a p _ w314287 _ _ h => w072120 l1 w285968 w924829 w497427 w811016 c0 g2 w731638 w002667 mk h4 a p w314287 h

theorem w889865 (y z : w662671 g ℤ) (A : v460876 g ℤ) : v987712 (y * z) A = v987712 y (v987712 z A) := by
  ext i j
  exact congrFun (mulVec_mulVec (fun q : w613553 g × w613553 g => A q.1 q.2) y z).symm (i, j)
theorem w174126 (γ : w467740 g) (A : v460876 g ℤ) : v987712 (w416691 γ) A = γ.1 * A * (γ⁻¹).1 := by
  ext i j
  simp only [v987712, w416691, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem w609482 (y : w662671 g ℤ) (a b : w613553 g × w613553 g) : v987712 y (single b.1 b.2 1) a.1 a.2 = y a b := by
  simp only [v987712, of_apply]
  rw [Finset.sum_eq_single b (fun q _ h => ?_) (by simp)]
  · simp
  · rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]
theorem w955015 {l : ℕ} {y z : w662671 g ℤ} (h : ∀ A, w217070 l (v987712 y A) (v987712 z A)) : w385141 l (y - z) := fun a b => by
  have := h (single b.1 b.2 1) a.1 a.2
  rwa [Matrix.sub_apply, w609482, w609482] at this

theorem w325278 (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) :
    O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact le_antisymm (w628849 _ a) (h.ge.trans (mul_le_of_le_one_right' (w628849 _ c)))
theorem w113747 (sys : w777587) {M l : ℕ} (w702372 : 0 < l) {c₀ : w529675 g M} {τ : w300491 g} (h : τ ∈ w499241 g)
    (n0 : w814753 M τ c₀ ≠ 0) : w911996 (2 * l) (w977481 (2 * l)) (v482476 l c₀ τ) ∧ w070671 (2 * l) (v482476 l c₀ τ) := by
  obtain ⟨S, H⟩ := sys g (2 * l) (by omega) τ h
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at S H
  refine ⟨?_, fun a => (H a).imp fun m hm => div_ne_zero hm n0⟩
  convert w457717 S (w814753 M τ c₀)⁻¹ using 2
  rw [v482476, div_eq_inv_mul]
theorem w179581 {l : ℕ} (w702372 : 0 < l) : v785893 l (w977481 (2 * l)) := fun n h => by
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast w702372.ne'
  refine ((w922891 w702372).zpow_eq_one_iff_dvd n).1 (Eq.trans ?_ h)
  rw [w977481, ex, ex, ← exp_int_mul]
  congr 1; push_cast; field_simp; ring
theorem w535501 {M l : ℕ} (M0 : 0 < M) (w702372 : 0 < l) (c₀ c : w529675 g M) (τ : w300491 g) {e : v574918 g}
    (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * e i) : v482476 l c₀ τ ((l : ℤ) • e) = v455516 M c₀ τ c := by
  rw [v482476, v455516, w514522, w243383 M τ c]
  congr 2
  funext i
  have : (4 : ℚ) * ((c i : ℕ) : ℤ) = M * e i := by exact_mod_cast h i
  rw [div_eq_div_iff (by positivity) (by positivity), Pi.smul_apply, smul_eq_mul]
  push_cast at this ⊢
  linear_combination -l * this
theorem w958624 {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (w702372 : 0 < l) {c₀ : w529675 g M} {τ : w300491 g}
    (S : w911996 (2 * l) (w977481 (2 * l)) (v482476 l c₀ τ)) (e : v574918 g) :
    ∃ n c, v482476 l c₀ τ ((l : ℤ) • e) = w977481 (2 * l) n * v455516 M c₀ τ c := by
  obtain ⟨q, rfl⟩ := d
  have lt : ∀ i, (e i % 4).toNat * q < 4 * q := fun i => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := S.w443008 ((l : ℤ) • fun i => e i % 4) fun i => e i / 4
  rw [w535501 M0 w702372 c₀ (fun i => ⟨_, lt i⟩) τ fun i => by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring] at this
  refine ⟨_, _, Eq.trans (congrArg _ (funext fun i => ?_)) this⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(l : ℤ) * Int.emod_add_mul_ediv (e i) 4
theorem w014123 {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (w702372 : 0 < l) {c₀ : w529675 g M} {τ : w300491 g}
    (S : w911996 (2 * l) (w977481 (2 * l)) (v482476 l c₀ τ)) (O : ValuationSubring ℂ) (h : ∀ c, v455516 M c₀ τ c ∈ O)
    {T : Finset (w529675 g M)} (q : w590911 T) {χ : ℂ} (hχ : χ ∈ O) (e : χ * ∏ c ∈ T, v455516 M c₀ τ c = 1) :
    w767388 O.valuation l (v482476 l c₀ τ) := fun a => by
  classical
  constructor
  · obtain ⟨n, c, e⟩ := w958624 M0 d w702372 S a
    rw [e, map_mul, w522322 _ S (by omega), one_mul]
    exact (O.valuation_le_one_iff _).2 (h c)
  · obtain ⟨c, hc, k⟩ := q.2 a
    choose m hm using k
    refine ⟨m, ?_⟩
    rw [show (l : ℤ) • a + (2 * l : ℤ) • m = (l : ℤ) • (a + (2 : ℤ) • m) by module,
      w535501 M0 w702372 c₀ c τ fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hm i]
    rw [← Finset.mul_prod_erase T _ hc, mul_left_comm] at e
    have := congrArg O.valuation e
    rw [map_mul, map_one] at this
    exact le_antisymm ((O.valuation_le_one_iff _).2 (h c)) (this.ge.trans (mul_le_of_le_one_right'
      ((O.valuation_le_one_iff _).2 (mul_mem hχ (prod_mem fun c _ => h c)))))
theorem w047800 {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (w702372 : 0 < l) {c₀ : w529675 g M} {τ : w300491 g}
    (S : w911996 (2 * l) (w977481 (2 * l)) (v482476 l c₀ τ)) (h : ∀ c, IsAlgebraic ℚ (v455516 M c₀ τ c)) (a : v574918 g) :
    IsAlgebraic ℚ (v482476 l c₀ τ a) := by
  have w674330 : IsIntegral (integralClosure ℚ ℂ) (2 ^ g * v482476 l c₀ τ a) :=
    v950772 S (by omega) (integralClosure ℚ ℂ).toSubring (fun m => by
      obtain ⟨n, c, e⟩ := w958624 M0 d w702372 S ((2 : ℤ) • m)
      rw [show (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m by module, e]
      refine IsIntegral.mul (IsIntegral.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (h c).isIntegral
      · have := Int.natAbs_pos.2 (show (2 * l : ℤ) ≠ 0 by omega); positivity
      · rw [v064514 S]; exact isIntegral_one) a
  have := (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (2 ^ g)⁻¹)).mul (isIntegral_trans (R := ℚ) _ w674330)
  rw [map_inv₀, map_pow, map_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at this
  exact this.isAlgebraic
theorem w504587 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : w521768 O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1)
    {z : ℂ} (e : z ^ n = 1) : σ z = z := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have w569478 := w725485 O.valuation n0 e
  have z0 : z ≠ 0 := by rintro rfl; simp at w569478
  have := h z (IsIntegral.of_pow (R := ℚ) (Nat.pos_of_ne_zero n0) (e ▸ isIntegral_one)).isAlgebraic
    ((O.valuation_le_one_iff _).1 w569478.le)
  refine (div_eq_one_iff_eq z0).1 (w233758 O.valuation hn (by rw [div_pow, ← map_pow, e, map_one, div_one]) ?_)
  rwa [div_sub_one z0, map_div₀, w569478, div_one]

theorem w790451 (w606828 : w334258) (w133764 : w800042) (c0 : v458626) (h4 : w347176) (sys : w777587) : w401313 := by
  rintro g M m lv I c₀ ⟨T, c₁⟩ τ τ' S X 𝔥 N₀ v l ⟨hτ, hτ', n0, w894717, w112077, w012213⟩ ⟨q, e1, e2, -⟩ alg a p lp lo
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have w702372 := lp.pos
  obtain ⟨S1, H1⟩ := w113747 sys w702372 hτ n0
  obtain ⟨w649985, H2⟩ := w113747 sys w702372 hτ' w894717
  simp only [fun c => (w012213 c).1] at e1
  simp only [fun c => (w012213 c).2] at e2
  have key : ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → w521768 O σ →
      (∀ c, σ (S (I.u c)) = S (I.u' c)) → ∀ γ : w467740 g, w508730 32 γ.1 → v667774 (S I.ζ) (v482476 l c₀ τ) (v482476 l c₀ τ') O γ.1 →
      ∃ u, w180751 σ τ τ' u ∧ w217070 4 (u 4) 1 ∧ (w293067 l (u l) = w293067 l γ.1 ∨ w293067 l (u l) = -w293067 l γ.1) := by
    rintro O σ v1 hO w711549 hσ γ pm ⟨k', rel⟩
    rw [← Nat.cast_mul] at v1
    have w910977 := w325278 O (Dvd.intro l rfl) v1
    have v2 : O.valuation 2 = 1 := w325278 O (a := 2) (Dvd.dvd.trans (by norm_num) d) w910977
    have w849435 : 0 < 8 * M ^ 2 := by positivity
    have w617143 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (w922891 w849435).pow_eq_one
    have w569478 := w725485 O.valuation w849435.ne' w617143
    obtain ⟨u, mk, w144888, k, hk⟩ := w606828 g M lv σ c₀ τ hτ τ' hτ' n0 (w504587 w711549 (by
      rw [show ((8 * M ^ 2 : ℕ) : ℂ) = 2 ^ 3 * M ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, w910977]
      simp) w617143) fun c => by rw [← (w012213 c).1, ← (w012213 c).2, hσ]
    have w238667 : w217070 32 (u 32) 1 := by
      have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
      exact w944662 (mk.w555095 _ _ (by omega) this) (w047994.w628060 this w144888)
    have w069785 : 0 < 32 * l ^ 2 := by positivity
    have w979360 := w014123 M0 d w702372 S1 O (fun c => (w012213 c).1 ▸ hO _) q (hO _) e1
    have G2 := w014123 M0 d w702372 w649985 O (fun c => (w012213 c).2 ▸ hO _) q (hO _) e2
    have fr := v456095 O.valuation l lo w649985 H2 v2 (w325278 O (Dvd.intro_left M rfl) v1) (w179581 w702372) G2
      (.inl (w944662 (w828437 (mk.w555095 _ _ w069785 (Dvd.intro _ rfl))) w238667)) pm
      (κ := ex (1 / (8 * M ^ 2)) ^ k' / ex (1 / (8 * M ^ 2)) ^ k) (by simp only [map_div₀, map_pow, w569478]; simp)
      fun x => by
        have h1 := w711549 _ (w047800 M0 d w702372 S1 (fun c => (w012213 c).1 ▸ alg _) x)
          ((O.valuation_le_one_iff _).1 (w096066 _ S1 H1 (by omega) v2 w979360 x).1)
        have h2 := O.valuation.map_add_lt h1 (rel x)
        rw [hk l _ w069785 dvd_rfl, w112077, sub_add_sub_cancel] at h2
        have z0 := pow_ne_zero k (w714227 (1 / (8 * M ^ 2)))
        rwa [← mul_div_cancel₀ (ex (1 / (8 * M ^ 2)) ^ k') z0, mul_assoc, ← mul_sub, map_mul, map_pow, w569478,
          one_pow, one_mul] at h2
    have co := w047994.w343131.1 (mk.w555095 l _ w069785 ⟨32 * l, by ring⟩)
    exact ⟨u, mk, w944662 (mk.w555095 4 32 (by norm_num) (by norm_num)) (w047994.w628060 (by norm_num) w238667),
      fr.imp (fun h => co.trans (w047994.w343131.1 h)) fun h => co.trans ((w047994.w343131.1 h).trans (map_neg _ _))⟩
  by_cases ex : ∃ σ₀ u₀, ∃ γ₀ : w467740 g, w180751 σ₀ τ τ' u₀ ∧ w217070 4 (u₀ 4) 1 ∧
      (w293067 l (u₀ l) = w293067 l γ₀.1 ∨ w293067 l (u₀ l) = -w293067 l γ₀.1)
  swap
  · exact ⟨0, fun O σ a b c d γ e f => let ⟨u, h⟩ := key O σ a b c d γ e f; (ex ⟨σ, u, γ, h⟩).elim⟩
  obtain ⟨σ₀, u₀, γ₀, mk₀, f₀, s₀⟩ := ex
  refine ⟨w416691 γ₀ * v * w416691 γ₀⁻¹, fun O σ v1 hO w711549 hσ γ pm rel => w955015 fun A => ?_⟩
  obtain ⟨u, mk, f, s⟩ := key O σ v1 hO w711549 hσ γ pm rel
  obtain ⟨u', mk', hu'⟩ := (c0 g σ₀ τ τ' u₀ mk₀).1
  have i0 := w047994.w343131.1 (hu' l w702372).1
  have w674330 := congrArg (w293067 l) (w842521 γ₀)
  have w399631 := congrArg (w293067 l) (w842521 γ)
  have w514551 := congrArg (w293067 l) (w069599 γ)
  rw [map_mul, map_one] at i0 w674330 w399631 w514551
  have s' : w293067 l (u' l) = w293067 l (γ₀⁻¹).1 ∨ w293067 l (u' l) = -w293067 l (γ₀⁻¹).1 :=
    s₀.imp (fun h => left_inv_eq_right_inv (h ▸ i0) w674330) fun h =>
      left_inv_eq_right_inv (h ▸ i0) (by rw [neg_mul_neg, w674330])
  have w169351 : ∀ Y Z : v460876 g ℤ, w217070 l (u' l * u l * Y) (Z * (u' l * u l)) ↔
      w293067 l (γ₀⁻¹).1 * w293067 l γ.1 * w293067 l Y = w293067 l Z * (w293067 l (γ₀⁻¹).1 * w293067 l γ.1) := fun Y Z => by
    rw [w047994.w343131]
    rcases s with s | s <;> rcases s' with s' | s' <;>
      simp only [map_mul, s, s', mul_neg, neg_mul, neg_neg, neg_inj]
  have := (w169351 _ _).1 (w133764 g _ τ _ 𝔥 N₀ v ((h4 g).1 _ _ _ _ _ _ _ mk mk')
    (.inl (w944662 (w904567 (w696348 _ _) (w944662 f (w828437 f₀))) (hu' 4 (by norm_num)).1)) a p l w702372 A
    ((γ₀⁻¹).1 * (γ.1 * A * (γ⁻¹).1) * γ₀.1) ((w169351 _ _).2 (by
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (w293067 l γ₀.1), w674330, one_mul, w514551, mul_one])))
  simp only [w889865, w174126, inv_inv]
  rw [w047994.w343131, map_mul, map_mul, map_mul, map_mul, ← one_mul (w293067 l γ.1), ← w674330, mul_assoc (w293067 l γ₀.1),
    mul_assoc (w293067 l γ₀.1), this]
  simp only [mul_assoc, w399631, mul_one]

end w810138.w292825
