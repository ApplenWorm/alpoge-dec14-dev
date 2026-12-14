module
public import P.M35595

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

namespace w713335

section w991617
variable {F : Type} [Field F] [NumberField F]

theorem w552000 (c : F) : 0 ≤ ht c :=
  div_nonneg (Height.zero_le_logHeight₁ c) (Nat.cast_nonneg _)

theorem w488754 (P : F[X][X]) : 0 ≤ v319926 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w552000 _

end w991617

section Model
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def w529409 (N : ℕ) (e : F) (r : F[X]) : F[X] :=
  ∑ k ∈ Finset.range (r.natDegree + 1), C (r.coeff k) * (C e * X + 1) ^ k * X ^ (N - k)

theorem w644209 {t x : K} {e : F} (hx : t * x = algebraMap F K e * t + 1) {N : ℕ}
    {r : F[X]} (hr : r.natDegree ≤ N) : aeval t (w529409 N e r) = t ^ N * aeval x r := by
  rw [aeval_eq_sum_range (p := r) x, Finset.mul_sum]
  simp only [w529409, map_sum, map_mul, map_pow, map_add, aeval_C, aeval_X, map_one]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left, ← hx, Algebra.smul_def, pow_add, mul_pow]
  ring

def w460493 (P₀ : F[X][X]) (g : ℕ) (e : F) : F[X][X] :=
  X ^ P₀.natDegree + ∑ i ∈ Finset.range P₀.natDegree,
    C (w529409 (g * (P₀.natDegree - i)) e
      (P₀.coeff i * P₀.leadingCoeff ^ (P₀.natDegree - 1 - i))) * X ^ i

theorem w734112 (P₀ : F[X][X]) (g : ℕ) (e : F) :
    (w460493 P₀ g e).Monic ∧ (w460493 P₀ g e).natDegree = P₀.natDegree := by
  have hlt : (∑ i ∈ Finset.range P₀.natDegree, C (w529409 (g * (P₀.natDegree - i)) e
      (P₀.coeff i * P₀.leadingCoeff ^ (P₀.natDegree - 1 - i))) * X ^ i).degree <
      (P₀.natDegree : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.mp hi)
  have hm : (w460493 P₀ g e).Monic := monic_X_pow_add (by simpa using hlt)
  refine ⟨hm, ?_⟩
  unfold w460493
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using hlt), natDegree_X_pow]

theorem w466442 (P₀ : F[X][X]) {g : ℕ} (w795580 : w027929 P₀ g) {i : ℕ}
    (hi : i < P₀.natDegree) :
    (P₀.coeff i * P₀.leadingCoeff ^ (P₀.natDegree - 1 - i)).natDegree ≤ g * (P₀.natDegree - i) := by
  have h1 : (P₀.leadingCoeff ^ (P₀.natDegree - 1 - i)).natDegree ≤ (P₀.natDegree - 1 - i) * g :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (w795580.2 _))
  have h2 : P₀.natDegree - i = (P₀.natDegree - 1 - i) + 1 := by omega
  refine natDegree_mul_le.trans ?_
  rw [h2]
  nlinarith [w795580.2 i]

theorem w950732 {R : Type} [CommRing R] (t a : R) {g n i : ℕ} (hi : i < n) :
    t ^ (g * n) * a ^ (n - 1) = t ^ (g * (n - i)) * a ^ (n - 1 - i) * (t ^ g) ^ i * a ^ i := by
  obtain ⟨j, rfl⟩ : ∃ j, n = i + 1 + j := ⟨n - i - 1, by omega⟩
  rw [show i + 1 + j - 1 - i = j by omega, show i + 1 + j - i = j + 1 by omega,
    show i + 1 + j - 1 = i + j by omega, ← pow_mul]
  ring

theorem w594939 {R : Type} [CommRing R] (t a y : R) {g n : ℕ} (hn : 0 < n) :
    (a * y * t ^ g) ^ n = t ^ (g * n) * a ^ (n - 1) * (a * y ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [show 0 + m + 1 - 1 = m by omega, pow_mul]
  ring

theorem w782294 {t x y₀ : K} {e : F} (hx : t * x = algebraMap F K e * t + 1)
    {P₀ : F[X][X]} {g : ℕ} (w795580 : w027929 P₀ g) (hn : 0 < P₀.natDegree)
    (w432456 : P₀.eval₂ (aeval x : F[X] →ₐ[F] K).toRingHom y₀ = 0) :
    (w460493 P₀ g e).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom
      (aeval x P₀.leadingCoeff * y₀ * t ^ g) = 0 := by
  have key : (w460493 P₀ g e).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom
      (aeval x P₀.leadingCoeff * y₀ * t ^ g) = t ^ (g * P₀.natDegree) *
        aeval x P₀.leadingCoeff ^ (P₀.natDegree - 1) *
          P₀.eval₂ (aeval x : F[X] →ₐ[F] K).toRingHom y₀ := by
    rw [eval₂_eq_sum_range (p := P₀), Finset.sum_range_succ, mul_add, add_comm]
    simp only [w460493, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_natDegree]
    congr 1
    · exact w594939 _ _ _ hn
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [w644209 hx (w466442 P₀ w795580 hi'), map_mul, map_pow,
        w950732 t (aeval x P₀.leadingCoeff) (g := g) hi']
      ring
  rw [key, w432456, mul_zero]

theorem w053482 {t t₀ : K} {e : F} (ht : t * (t₀ - algebraMap F K e) = 1) :
    t * t₀ = algebraMap F K e * t + 1 := by
  linear_combination ht

theorem w581862 {t t₀ : K} {e : F} (ht : t * (t₀ - algebraMap F K e) = 1) :
    F⟮t⟯ = F⟮t₀⟯ := by
  have w846707 : t ≠ 0 := left_ne_zero_of_mul_eq_one ht
  have h₀ : t₀ = algebraMap F K e + t⁻¹ := by
    field_simp
    linear_combination ht
  have h₁ : t = (t₀ - algebraMap F K e)⁻¹ := (eq_inv_of_mul_eq_one_left ht)
  apply le_antisymm
  · rw [adjoin_simple_le_iff, h₁]
    exact inv_mem (sub_mem (mem_adjoin_simple_self F t₀) (IntermediateField.algebraMap_mem _ e))
  · rw [adjoin_simple_le_iff, h₀]
    exact add_mem (IntermediateField.algebraMap_mem _ e) (inv_mem (mem_adjoin_simple_self F t))

theorem w819405 {P₀ : F[X][X]} {t₀ y₀ t : K} {g : ℕ} {e : F}
    (hP₀ : w887255 P₀ t₀ y₀) (w795580 : w027929 P₀ g) (ht : t * (t₀ - algebraMap F K e) = 1) :
    w887255 (w460493 P₀ g e) t (aeval t₀ P₀.leadingCoeff * y₀ * t ^ g) := by
  have w846707 : t ≠ 0 := left_ne_zero_of_mul_eq_one ht
  have hadj := w581862 ht
  have hP0 : P₀ ≠ 0 := fun h => by simpa [h] using hP₀.natDegree_pos
  have hα : aeval t₀ P₀.leadingCoeff ≠ 0 := fun h =>
    hP₀.transcendental ⟨_, leadingCoeff_ne_zero.mpr hP0, h⟩
  obtain ⟨-, w529655⟩ := w734112 P₀ g e
  refine ⟨fun h => hP₀.transcendental ?_, ?_,
    w782294 (w053482 ht) w795580 hP₀.natDegree_pos hP₀.root,
    w529655 ▸ hP₀.natDegree_pos, ?_⟩
  · have h₀ : t₀ = algebraMap F K e + t⁻¹ := by
      field_simp
      linear_combination ht
    rw [h₀]
    exact (isIntegral_algebraMap.add h.inv.isIntegral).isAlgebraic
  · rw [eq_top_iff, ← hP₀.adjoin_eq, adjoin_le_iff]
    have hsub : F⟮t⟯ ≤ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ :=
      adjoin_simple_le_iff.mpr (subset_adjoin F _ (by simp))
    have ht₀ : t₀ ∈ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ :=
      hsub (hadj ▸ mem_adjoin_simple_self F t₀)
    have hy : aeval t₀ P₀.leadingCoeff * y₀ * t ^ g ∈ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ :=
      subset_adjoin F _ (by simp)
    have hα' : aeval t₀ P₀.leadingCoeff ∈ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ :=
      hsub (hadj ▸ algebra_adjoin_le_adjoin F {t₀} (aeval_mem_adjoin_singleton F t₀))
    have htm : t ∈ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ := subset_adjoin F _ (by simp)
    rintro z (rfl | rfl)
    · exact ht₀
    · have hz : z = aeval t₀ P₀.leadingCoeff * z * t ^ g / (aeval t₀ P₀.leadingCoeff * t ^ g) := by
        field_simp
      have hq := div_mem hy (mul_mem hα' (pow_mem htm g))
      rwa [← hz] at hq
  · rw [w529655, hP₀.natDegree_eq, hadj]

theorem w911407 {L : Type} [Field L] [NumberField L] (n : ℕ) :
    Height.logHeight₁ (n : L) ≤ finrank ℚ L * n := by
  have h : (n : L) = ∑ _i ∈ Finset.range n, (1 : L) := by simp
  rw [h]
  refine (Height.logHeight₁_sum_le _ _).trans ?_
  simp only [Height.logHeight₁_one, Finset.sum_const_zero, add_zero, Finset.card_range]
  rw [totalWeight_eq_finrank]
  gcongr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans (by linarith)

theorem w229109 {L : Type} [Field L] [NumberField L] (n : ℕ) : ht (n : L) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  rw [ht, div_le_iff₀ hd]
  linarith [w911407 (L := L) n]

theorem w140829 {N : ℕ} (e : F) {r : F[X]} (hr : r.natDegree ≤ N) :
    (w529409 N e r).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hr
  have h1 : (C e * X + 1 : F[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  refine (natDegree_mul_le).trans ?_
  refine (add_le_add ((natDegree_mul_le).trans (add_le_add (natDegree_C _).le
    (natDegree_pow_le.trans (Nat.mul_le_mul_left k h1)))) (natDegree_X_pow_le _)).trans ?_
  omega

theorem w683914 {P₀ : F[X][X]} {g : ℕ} (w795580 : w027929 P₀ g)
    (e : F) (i : ℕ) :
    ((w460493 P₀ g e).coeff i).natDegree ≤ g * g := by
  simp only [w460493, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h1 h2
  · omega
  · simp
  · rw [zero_add]
    refine (w140829 e (w466442 P₀ w795580 ‹_›)).trans ?_
    exact Nat.mul_le_mul_left g ((Nat.sub_le _ _).trans w795580.1)
  · simp

end Model

section w075803
variable {F : Type} [Field F] [NumberField F]

def w366165 (r : F[X]) (β : ℝ) : Prop := ∀ j, ht (r.coeff j) ≤ β

theorem w158926 : ht (0 : F) = 0 := by simp [ht]

theorem w748277 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  simp only [ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)

theorem w718574 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log s.card) (finrank ℚ F : ℝ)]

theorem w012113 {r s : F[X]} {D x a b : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 3 ≤ x)
    (hD : 2 * D + 1 ≤ x) (hr : w366165 r (x ^ a * (1 + H))) (hs : w366165 s (x ^ b * (1 + H)))
    (hrd : r.natDegree ≤ D) (w361782 : s.natDegree ≤ D) :
    w366165 (r * s) (x ^ (a + b + 2) * (1 + H)) := by
  intro j
  have hpos : (0 : ℝ) ≤ x ^ (a + b + 2) * (1 + H) := by positivity
  by_cases hj : j ≤ 2 * D
  · rw [coeff_mul]
    refine (w718574 _ _).trans ?_
    refine (add_le_add le_rfl (Finset.sum_le_sum fun p _ =>
      (w748277 _ _).trans (add_le_add (hr _) (hs _)))).trans ?_
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    have w463900 : Real.log ((j + 1 : ℕ) : ℝ) ≤ (j + 1) * (1 + H) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))
      push_cast at this ⊢
      nlinarith
    have w083233 : (j + 1) * (x ^ a + x ^ b + 1) ≤ x ^ (a + b + 2) := by
      have h1 : x ^ a ≤ x ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : x ^ b ≤ x ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 1 ≤ x ^ (a + b) := Nat.one_le_pow _ _ (by omega)
      have h4 : x ^ (a + b + 2) = x * (x * x ^ (a + b)) := by ring
      have h5 : j + 1 ≤ x := by omega
      rw [h4]
      calc (j + 1) * (x ^ a + x ^ b + 1) ≤ x * (3 * x ^ (a + b)) :=
            Nat.mul_le_mul h5 (by omega)
        _ ≤ x * (x * x ^ (a + b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)
    have w830783 : ((j + 1 : ℕ) : ℝ) * ((x : ℝ) ^ a + (x : ℝ) ^ b + 1) ≤ (x : ℝ) ^ (a + b + 2) := by
      exact_mod_cast w083233
    have w385406 : 0 ≤ 1 + H := by linarith
    push_cast at w830783 w463900 ⊢
    have hm := mul_le_mul_of_nonneg_right w830783 w385406
    linarith [w463900, hm]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt (by omega)), w158926]
    exact hpos

theorem w248593 {r : F[X]} {x a b : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 1 ≤ x) (hab : a ≤ b)
    (hr : w366165 r (x ^ a * (1 + H))) : w366165 r (x ^ b * (1 + H)) := fun j =>
  (hr j).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hx) hab)
    (by linarith))

theorem w903826 {r : F[X]} {d D x a : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 3 ≤ x)
    (hD : 2 * D + 1 ≤ x) (hr : w366165 r (x ^ a * (1 + H))) (hrd : r.natDegree ≤ d) :
    ∀ m, m * d ≤ D → d ≤ D → w366165 (r ^ m) (x ^ (m * (a + 2)) * (1 + H))
  | 0, _, _ => fun j => by
    rw [pow_zero, coeff_one]
    split_ifs
    · simp [ht]
      linarith
    · rw [w158926]; positivity
  | m + 1, hm, hd => by
    rw [pow_succ, show (m + 1) * (a + 2) = m * (a + 2) + a + 2 by ring]
    exact w012113 hH hx hD (w903826 hH hx hD hr hrd m (by nlinarith) hd) hr
      (natDegree_pow_le.trans (by nlinarith)) (hrd.trans hd)

theorem w660416 {r : F[X]} {c : F} {x a b : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 2 ≤ x)
    (hc : ht c ≤ x ^ a * (1 + H)) (hr : w366165 r (x ^ b * (1 + H))) :
    w366165 (C c * r) (x ^ (a + b + 1) * (1 + H)) := by
  intro j
  rw [coeff_C_mul]
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have h1 : (x : ℝ) ^ a ≤ x ^ (a + b) := pow_le_pow_right₀ hx1 (by omega)
  have h2 : (x : ℝ) ^ b ≤ x ^ (a + b) := pow_le_pow_right₀ hx1 (by omega)
  have h3 : (x : ℝ) ^ (a + b + 1) = x ^ (a + b) * x := pow_succ _ _
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have h0 : (0 : ℝ) ≤ x ^ (a + b) := by positivity
  have w385406 : 0 ≤ 1 + H := by linarith
  refine (w748277 _ _).trans ((add_le_add hc (hr j)).trans ?_)
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_right h1 w385406, mul_le_mul_of_nonneg_right h2 w385406,
    mul_le_mul_of_nonneg_left hx' (mul_nonneg h0 w385406)]

theorem w865951 {r : F[X]} {β : ℝ} (hβ : 0 ≤ β) (hr : w366165 r β) (n : ℕ) :
    w366165 (r * X ^ n) β := by
  intro j
  rw [coeff_mul_X_pow']
  split_ifs
  · exact hr _
  · rw [w158926]; exact hβ

theorem w192238 {m x a : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 2 ≤ x) (hm : m ≤ x)
    (f : ℕ → F[X]) (hf : ∀ k ∈ Finset.range m, w366165 (f k) (x ^ a * (1 + H))) :
    w366165 (∑ k ∈ Finset.range m, f k) (x ^ (a + 2) * (1 + H)) := by
  intro j
  rw [finsetSum_coeff]
  refine (w718574 _ _).trans ?_
  refine (add_le_add le_rfl (Finset.sum_le_sum fun k hk => hf k hk j)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have w385406 : 0 ≤ 1 + H := by linarith
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hm' : (m : ℝ) ≤ x := by exact_mod_cast hm
  have w463900 : Real.log m ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast h : (0 : ℝ) < m)]
  have h1 : (1 : ℝ) ≤ x ^ a := one_le_pow₀ (by linarith)
  have h3 : (x : ℝ) ^ (a + 2) = x ^ a * x * x := by ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [h3]
  have hA : (1 : ℝ) ≤ x ^ a * (1 + H) := by nlinarith
  have f1 : (m : ℝ) * (x ^ a * (1 + H)) ≤ x * (x ^ a * (1 + H)) :=
    mul_le_mul_of_nonneg_right hm' (by linarith)
  have f2 : (m : ℝ) ≤ x * (x ^ a * (1 + H)) := by nlinarith
  have w207706 : 2 * (x * (x ^ a * (1 + H))) ≤ x * (x * (x ^ a * (1 + H))) :=
    mul_le_mul_of_nonneg_right hx' (by positivity)
  have e1 : (x : ℝ) ^ a * x * x * (1 + H) = x * (x * (x ^ a * (1 + H))) := by ring
  rw [e1]
  linarith

theorem w130563 {e x : ℕ} {H : ℝ} (hH : 0 ≤ H) (he : e ≤ x) :
    w366165 (C (e : F) * X + 1) (x ^ 1 * (1 + H)) := by
  have hx : ((e : ℕ) : ℝ) ≤ x ^ 1 * (1 + H) := by
    have : ((e : ℕ) : ℝ) ≤ x := by exact_mod_cast he
    nlinarith
  have h0 : (0 : ℝ) ≤ x ^ 1 * (1 + H) := by positivity
  intro j
  rw [coeff_add, coeff_C_mul_X, coeff_one]
  split_ifs
  · omega
  · simpa using (w229109 e).trans hx
  · simpa [ht] using h0
  · simpa [ht] using h0

theorem w715375 {r : F[X]} {N e x a : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 3 ≤ x)
    (hD : 2 * N + 1 ≤ x) (he : e ≤ x) (hN : 1 ≤ N) (hr : w366165 r (x ^ a * (1 + H)))
    (hrd : r.natDegree ≤ N) : w366165 (w529409 N (e : F) r) (x ^ (a + 3 * N + 3) * (1 + H)) := by
  unfold w529409
  refine w192238 (a := a + 3 * N + 1) hH (by omega) (by omega) _ fun k hk => ?_
  have hk' : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hrd
  have w745081 := w130563 (F := F) hH he (H := H)
  have w462571 := w903826 hH hx hD w745081 ((natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))) k (by omega) hN
  have w420389 := w248593 hH (by omega) (show k * (1 + 2) ≤ 3 * N by omega) w462571
  have hC := w660416 hH (by omega) (hr k) w420389
  rw [show a + 3 * N + 1 = a + 3 * N + 1 from rfl]
  exact w865951 (by positivity) hC _

theorem w189626 (P₀ : F[X][X]) (i j : ℕ) :
    ht ((P₀.coeff i).coeff j) ≤ v319926 P₀ := by
  by_cases hi : i ∈ P₀.support
  · by_cases hj : j ∈ (P₀.coeff i).support
    · refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j ∈ (P₀.coeff i).support,
        ht ((P₀.coeff i).coeff j)) (fun _ _ => Finset.sum_nonneg fun _ _ => w552000 _) hi)
      exact Finset.single_le_sum (f := fun j => ht ((P₀.coeff i).coeff j))
        (fun _ _ => w552000 _) hj
    · rw [notMem_support_iff.mp hj, w158926]
      exact w488754 P₀
  · rw [notMem_support_iff.mp hi, coeff_zero, w158926]
    exact w488754 P₀

end w075803

end w713335

end w387988.w897473
