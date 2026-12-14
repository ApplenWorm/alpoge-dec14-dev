import P.M80315

noncomputable section

namespace w439130.w611278.w960669.w375718

open MvPolynomial Matrix w439130.w611278 w439130.w611278.w960669 w595962 w277889 w242173.K
open scoped Nat

variable {g M s D : ℕ}

abbrev w750559 (g M s D : ℕ) : Type :=
  (Fin s → w935068 g M × w935068 g M) × (Fin D → Fin s × (Fin g → w246527 g M) × Fin g)

abbrev w423264 (q : w750559 g M s D) (j : Fin s) : Type := {i : Fin D // (q.2 i).1 = j}

def w791924 (q : w750559 g M s D) (j : Fin s) (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑ x : w423264 q j → Fin g, (∏ i, (M : ℂ) ^ (g - 1) * w537328 τ (q.2 i.1).2 (x i)) *
    ∑ t ∈ (Finset.univ : Finset (w423264 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
      (((M : ℂ) ^ t.card * w970752 (t.val.map x) M τ 0 (q.1 j).1) *
        ((M : ℂ) ^ (Finset.univ \ t).card * w970752 ((Finset.univ \ t).val.map x) M τ 0 (q.1 j).2))

theorem w617878 (hH : w915145) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (q : w750559 g M s D) (j : Fin s) :
    v259780 τ (q.1 j) (∏ i with (q.2 i).1 = j, w391372 τ (q.2 i).2) =
      ∑ x : w423264 q j → Fin g, (∏ i, w537328 τ (q.2 i.1).2 (x i)) *
        ∑ t ∈ (Finset.univ : Finset (w423264 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
          (w970752 (t.val.map x) M τ 0 (q.1 j).1 * w970752 ((Finset.univ \ t).val.map x) M τ 0 (q.1 j).2) := by
  obtain ⟨w745081, hmono⟩ := hH g M τ (q.1 j) hτ
  let L : MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ := IsLinearMap.mk' _ w745081
  have hL : ∀ P, v259780 τ (q.1 j) P = L P := fun _ => rfl
  rw [Finset.prod_subtype (Finset.univ.filter fun i => (q.2 i).1 = j) (p := fun i => (q.2 i).1 = j)
    (fun i => by simp)]
  simp only [w654241]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, hL, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, C_mul', map_smul, smul_eq_mul, ← hL, hmono]

theorem w702625 (hH : w915145) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (q : w750559 g M s D) : (M : ℂ) ^ (g * D) * w205698 τ q = ∏ j, w791924 q j τ := by
  have hcard : D = ∑ j : Fin s, Fintype.card (w423264 q j) := by
    simp only [w423264, Fintype.card_subtype]
    simpa using Finset.card_eq_sum_card_fiberwise (f := fun i => (q.2 i).1) (s := Finset.univ)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _
  have w462571 : (M : ℂ) ^ (g * D) = ∏ j : Fin s, (M : ℂ) ^ (g * Fintype.card (w423264 q j)) := by
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← hcard]
  rw [w462571, w205698, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  set n := Fintype.card (w423264 q j)
  have hn : g * n = (g - 1) * n + n := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have : n = 0 := Fintype.card_eq_zero_iff.2 ⟨fun i => by have := (q.2 i.1).2.2.isLt; omega⟩
      simp [this]
    · rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
  rw [w617878 hH hτ, w791924]
  simp only [Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
  have ht : t.card + (Finset.univ \ t).card = n := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t), Finset.card_univ]
  have e : (M : ℂ) ^ (g * n) = ((M : ℂ) ^ (g - 1)) ^ n * ((M : ℂ) ^ t.card * (M : ℂ) ^ (Finset.univ \ t).card) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ht, hn]
  rw [e]
  ring

theorem w559222 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ g * g := by
  simpa using Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))

def w438239 (g : ℕ) : ℕ := g * (1 + 2 * g + Fintype.card (Sym2 (Fin g))) + g !

def w008383 (g D : ℕ) : ℕ := D * (w438239 g + Fintype.card (Sym2 (Fin g))) +
  (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)) + 2 ^ D) + Fintype.card (Sym2 (Fin g)) + (g + 1) ^ D

theorem w984455 (e : w246527 g M) (j : Fin g) :
    w787938 {ξ | w421579 (v348260 M ξ)} (1 + 2 * g) fun ξ => (M : ℂ) * v049955 (v348260 M ξ) e j := by
  have h := w780800 (M := M) {j} e.1
  rw [Multiset.card_singleton] at h
  exact h.congr fun ξ _ => by rw [pow_one]; rfl

theorem w009394 (q : (Fin g → w246527 g M) × Fin g) (l : Fin g) :
    w787938 {ξ | w421579 (v348260 M ξ)} (w438239 g) fun ξ => (M : ℂ) ^ (g - 1) * w537328 (v348260 M ξ) q l := by
  have h := w787938.det (H := {ξ | w421579 (v348260 M ξ)}) (A := 1 + 2 * g)
    (F := fun ξ => ((M : ℂ) • (of fun i j => v049955 (v348260 M ξ) (q.1 i) j)ᵀ).updateRow l (Pi.single q.2 1))
    fun i j => ?_
  · rw [Fintype.card_fin] at h
    exact h.congr fun ξ _ => (w202081 _ q l).symm
  · by_cases hi : i = l
    · by_cases hj : j = q.2
      · exact ((w787938.const (H := {ξ | w421579 (v348260 M ξ)}) (z := 1) IsOfFinOrder.one).mono
          (Nat.zero_le _)).congr fun ξ _ => by simp [updateRow_apply, hi, hj]
      · exact ((w787938.v078602 (H := {ξ | w421579 (v348260 M ξ)}) (A := 1 + 2 * g) (s := (∅ : Finset Unit))
          (F := fun _ _ => 0) (by simp)).mono (by simp)).congr fun ξ _ => by simp [updateRow_apply, hi, hj]
    · exact (w984455 (q.1 j) i).congr fun ξ _ => by simp [updateRow_apply, hi]

theorem w115724 {ι : Type} (T : Finset ι) {f : ι → ℂ} {B : ℝ} (h : ∀ i ∈ T, ‖f i‖ ≤ B) :
    ‖∑ i ∈ T, f i‖ ≤ T.card * B :=
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))

theorem w245652 (q : w750559 g M s D) (j : Fin s) :
    w787938 {ξ | w421579 (v348260 M ξ)} (w008383 g D) fun ξ => w791924 q j (v348260 M ξ) := by
  set H : Set (Sym2 (Fin g) → ℂ) := {ξ | w421579 (v348260 M ξ)}
  have hn : Fintype.card (w423264 q j) ≤ D := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin D)
  have hP : ∀ x : w423264 q j → Fin g, w787938 H (Fintype.card (w423264 q j) * (w438239 g + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      ∏ i, (M : ℂ) ^ (g - 1) * w537328 (v348260 M ξ) (q.2 i.1).2 (x i) := fun x => by
    simpa using w787938.v227210 (s := Finset.univ) fun i _ => w009394 (M := M) (q.2 i.1).2 (x i)
  have hm : ∀ (u : Multiset (Fin g)) (c : w935068 g M) (k : ℕ), Multiset.card u = k → k ≤ D →
      w787938 H (D + 2 * g) fun ξ => (M : ℂ) ^ k * w970752 u M (v348260 M ξ) 0 c := by
    rintro u c k rfl hk
    exact (w780800 u c).mono (by omega)
  have hI : ∀ a : ℕ, IsOfFinOrder (Complex.I ^ a) := fun a =>
    (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Complex.I_pow_four⟩).pow
  have hS : ∀ x : w423264 q j → Fin g, w787938 H (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)) + 2 ^ D) fun ξ =>
      ∑ t ∈ (Finset.univ : Finset (w423264 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
        (((M : ℂ) ^ t.card * w970752 (t.val.map x) M (v348260 M ξ) 0 (q.1 j).1) *
          ((M : ℂ) ^ (Finset.univ \ t).card *
            w970752 ((Finset.univ \ t).val.map x) M (v348260 M ξ) 0 (q.1 j).2)) := fun x => by
    have hT : ∀ t ∈ (Finset.univ : Finset (w423264 q j)).powerset, w787938 H (2 * (D + 2 * g) + Fintype.card (Sym2 (Fin g)))
        fun ξ => Complex.I ^ (Finset.univ \ t).card *
          (((M : ℂ) ^ t.card * w970752 (t.val.map x) M (v348260 M ξ) 0 (q.1 j).1) *
            ((M : ℂ) ^ (Finset.univ \ t).card *
              w970752 ((Finset.univ \ t).val.map x) M (v348260 M ξ) 0 (q.1 j).2)) := fun t _ => by
      have h1 := hm (t.val.map x) (q.1 j).1 t.card (by rw [Multiset.card_map, Finset.card_val])
        ((Finset.card_le_univ t).trans hn)
      have h2 := hm ((Finset.univ \ t).val.map x) (q.1 j).2 (Finset.univ \ t).card (by rw [Multiset.card_map, Finset.card_val])
        ((Finset.card_le_univ _).trans hn)
      exact ((h1.mul h2).v319878 (hI _)).mono (le_of_eq (by ring))
    refine (w787938.v078602 hT).mono ?_
    rw [Finset.card_powerset, Finset.card_univ]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hn
    omega
  have hX : ∀ x : w423264 q j → Fin g, w787938 H (w008383 g D - (g + 1) ^ D) fun ξ =>
      (∏ i, (M : ℂ) ^ (g - 1) * w537328 (v348260 M ξ) (q.2 i.1).2 (x i)) *
        ∑ t ∈ (Finset.univ : Finset (w423264 q j)).powerset, Complex.I ^ (Finset.univ \ t).card *
          (((M : ℂ) ^ t.card * w970752 (t.val.map x) M (v348260 M ξ) 0 (q.1 j).1) *
            ((M : ℂ) ^ (Finset.univ \ t).card *
              w970752 ((Finset.univ \ t).val.map x) M (v348260 M ξ) 0 (q.1 j).2)) := fun x => by
    refine ((hP x).mul (hS x)).mono ?_
    have := Nat.mul_le_mul_right (w438239 g + Fintype.card (Sym2 (Fin g))) hn
    simp only [w008383]
    omega
  refine (w787938.v078602 fun x _ => hX x).mono ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have h1 : g ^ Fintype.card (w423264 q j) ≤ (g + 1) ^ D :=
    (Nat.pow_le_pow_left (Nat.le_succ g) _).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hn)
  simp only [w008383]
  generalize 2 ^ D = u
  omega

section Norm
variable {K : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w575038 (hK : 0 < K) (w976298 : w034953 (1 / (K : ℝ)) Ω) (e : w246527 g M) (j : Fin g) :
    ‖(M : ℂ) * v049955 Ω e j‖ ≤ M * 12 ^ (K * g) := by
  have h := w863562 (M := M) hK {j} e.1 w976298
  rw [Multiset.card_singleton, Nat.cast_one, one_pow, one_mul] at h
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem w102472 (hM : 0 < M) (hK : 0 < K) (w976298 : w034953 (1 / (K : ℝ)) Ω)
    (q : (Fin g → w246527 g M) × Fin g) (l : Fin g) :
    ‖(M : ℂ) ^ (g - 1) * w537328 Ω q l‖ ≤ g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g := by
  rw [w202081]
  refine w004440 _ fun i k => ?_
  have hB : (1 : ℝ) ≤ M * 12 ^ (K * g) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by norm_num))
  by_cases hi : i = l
  · rw [updateRow_apply, if_pos hi]
    by_cases hk : k = q.2
    · simp [hk, hB]
    · simp only [Pi.single_apply, hk, if_false, norm_zero]
      linarith
  · rw [updateRow_apply, if_neg hi, Matrix.smul_apply, transpose_apply, of_apply, smul_eq_mul]
    exact w575038 hK w976298 _ _

theorem w086032 (hK : 0 < K) (w976298 : w034953 (1 / (K : ℝ)) Ω) (u : Multiset (Fin g))
    (c : w935068 g M) {k : ℕ} (hu : Multiset.card u = k) (hk : k ≤ D) :
    ‖(M : ℂ) ^ k * w970752 u M Ω 0 c‖ ≤ ((M : ℝ) * D + 1) ^ D * 12 ^ (K * g) := by
  have h := w863562 (M := M) hK u c w976298
  rw [hu] at h
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have h1 : ((M : ℝ) * k) ^ k ≤ ((M : ℝ) * D + 1) ^ D := by
    refine (pow_le_pow_left₀ (by positivity) ?_ k).trans (pow_le_pow_right₀ (by nlinarith [M.cast_nonneg (α := ℝ), D.cast_nonneg (α := ℝ)]) hk)
    have : (k : ℝ) ≤ D := by exact_mod_cast hk
    nlinarith [M.cast_nonneg (α := ℝ)]
  calc (M : ℝ) ^ k * ‖w970752 u M Ω 0 c‖ ≤ (M : ℝ) ^ k * ((k : ℝ) ^ k * 12 ^ (K * g)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((M : ℝ) * k) ^ k * 12 ^ (K * g) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem w738554 (hM : 0 < M) (hK : 0 < K) (w976298 : w034953 (1 / (K : ℝ)) Ω)
    (q : w750559 g M s D) (j : Fin s) :
    ‖w791924 q j Ω‖ ≤ ((g : ℝ) + 1) ^ D * ((g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g) ^ D *
      (2 ^ D * (((M : ℝ) * D + 1) ^ D * 12 ^ (K * g)) ^ 2)) := by
  have hn : Fintype.card (w423264 q j) ≤ D := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin D)
  set w102596 : ℝ := g ! * ((M : ℝ) * 12 ^ (K * g)) ^ g
  set w536022 : ℝ := ((M : ℝ) * D + 1) ^ D * 12 ^ (K * g)
  have w291209 : 1 ≤ w102596 := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 g.factorial_ne_zero)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (one_le_pow₀ (by norm_num))))
  have w194011 : 0 ≤ w536022 := by positivity
  rw [w791924]
  refine (w115724 _ (B := w102596 ^ D * (2 ^ D * w536022 ^ 2)) fun x _ => ?_).trans ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [norm_prod]
      calc ∏ i, ‖(M : ℂ) ^ (g - 1) * w537328 Ω (q.2 i.1).2 (x i)‖ ≤ ∏ _i : w423264 q j, w102596 := by
            gcongr with i
            exact w102472 hM hK w976298 _ _
        _ = w102596 ^ Fintype.card (w423264 q j) := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ w102596 ^ D := pow_le_pow_right₀ w291209 hn
    · refine (w115724 _ (B := w536022 ^ 2) fun t _ => ?_).trans ?_
      · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_mul, sq]
        exact mul_le_mul
          (w086032 hK w976298 _ _ (by rw [Multiset.card_map, Finset.card_val])
            ((Finset.card_le_univ t).trans hn))
          (w086032 hK w976298 _ _ (by rw [Multiset.card_map, Finset.card_val])
            ((Finset.card_le_univ _).trans hn)) (norm_nonneg _) w194011
      · rw [Finset.card_powerset, Finset.card_univ]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : g ^ Fintype.card (w423264 q j) ≤ (g + 1) ^ D :=
      (Nat.pow_le_pow_left (Nat.le_succ g) _).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hn)
    exact_mod_cast this

end Norm

end w439130.w611278.w960669.w375718
