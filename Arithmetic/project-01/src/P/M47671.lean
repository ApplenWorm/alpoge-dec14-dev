import Mathlib
import P.M61274

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.C

namespace w066518

theorem w068569 (w513829 : w099071.J.w935334) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : w390237 x i k) :
    ∃ N : ℕ, v667774 N x i k := by
  unfold w390237 at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN, hm⟩ := (w513829 _).1 h
    exact ⟨N, hm, fun _ => hN⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, hN, fun h' => (hik h').elim⟩

theorem w738547 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) {X Y : ℝ} (h : X ≤ Y) :
    w290948 p i k i' k' X ⊆ w290948 p i k i' k' Y := by
  rintro x ⟨hx, N, N', h1, h2, r1, r2⟩
  exact ⟨hx, N, N', h1.trans h, h2.trans h, r1, r2⟩

theorem w754129 (hG : w099071.G.w847895) {L : Type} [Field L] [Algebra L ℂ] {K : Type} [Field K]
    [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ w687955 p, (fun a => σ (x a)) ∈ w687955 p) (σ : ℂ →ₐ[L] ℂ) {X : ℝ}
    {x : Fin n → ℂ} (hx : x ∈ w290948 p i k i' k' X) :
    (fun a => σ (x a)) ∈ w290948 p i k i' k' X := by
  obtain ⟨hV, N, N', h1, h2, r1, r2⟩ := hx
  exact ⟨hσ σ x hV, N, N', h1, h2, ⟨hG σ.toRingHom N _ _ r1.1, r1.2⟩,
    ⟨hG σ.toRingHom N' _ _ r2.1, r2.2⟩⟩

theorem w521246 (w821773 : v739701) (hG : w099071.G.w847895) {L : Type} [Field L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ w687955 p, (fun a => σ (x a)) ∈ w687955 p) {X : ℝ}
    (hfin : (w290948 p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ w290948 p i k i' k' X)
    (a : Fin n) : IsAlgebraic L (x a) := by
  by_contra w592256
  choose σ w634888 using fun m : ℤ => w821773 L (x a) w592256 m
  refine (Set.infinite_of_injective_forall_mem (f := fun m : ℤ => fun b => σ m (x b)) ?_
    (fun m => w754129 hG hσ (σ m) hx)) hfin
  intro m m' h
  have h1 := congrFun h a
  simp only [w634888] at h1
  exact_mod_cast add_left_cancel h1

theorem v728609 (w736210 : w400965) (hG : w099071.G.w847895) {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ w687955 p, (fun a => σ (x a)) ∈ w687955 p) {X : ℝ}
    (hfin : (w290948 p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ w290948 p i k i' k' X)
    [FiniteDimensional L (IntermediateField.adjoin L (Set.range x))] :
    Module.finrank L (IntermediateField.adjoin L (Set.range x)) ≤
      (w290948 p i k i' k' X).ncard := by
  set F := IntermediateField.adjoin L (Set.range x) with hF
  haveI : Algebra.IsAlgebraic L F := Algebra.IsAlgebraic.of_finite L F
  haveI := hfin.to_subtype
  have hmem : ∀ a, x a ∈ F := fun a => IntermediateField.subset_adjoin L _ ⟨a, rfl⟩
  let φ : (F →ₐ[L] ℂ) → w290948 p i k i' k' X := fun ι => ⟨fun a => ι ⟨x a, hmem a⟩, by
      obtain ⟨σ, w583788⟩ := w736210.1 L F F.val ι
      have he : (fun a => ι ⟨x a, hmem a⟩) = fun a => σ (x a) := by
        funext a
        rw [← w583788]
        rfl
      rw [he]
      exact w754129 hG hσ σ hx⟩
  have hinj : Function.Injective φ := by
    intro ι ι' h
    apply IntermediateField.adjoin_algHom_ext
    rintro y ⟨a, rfl⟩
    exact congrFun (congrArg Subtype.val h) a
  rw [← AlgHom.card L F ℂ, Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective φ hinj

set_option synthInstance.maxHeartbeats 200000 in
theorem w242273 {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (F : IntermediateField K0 ℂ) [FiniteDimensional K0 F] (y : ℂ) (hy : y ∈ F) :
    IsAlgebraic E y ∧ (minpoly E y).natDegree ≤ Module.finrank E K0 * Module.finrank K0 F := by
  haveI : IsScalarTower E F ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional E F := Module.Finite.trans K0 F
  have h1 : (minpoly E (⟨y, hy⟩ : F)).natDegree ≤ Module.finrank E F := minpoly.natDegree_le _
  have h2 : minpoly E (⟨y, hy⟩ : F) = minpoly E y :=
    (minpoly.algebraMap_eq (algebraMap F ℂ).injective _).symm
  rw [Module.finrank_mul_finrank E K0 F]
  refine ⟨?_, h2 ▸ h1⟩
  have hi : IsIntegral E (⟨y, hy⟩ : F) := IsIntegral.of_finite E _
  exact (hi.map (IsScalarTower.toAlgHom E F ℂ)).isAlgebraic

theorem w687889 {r : ℕ} {t : Fin r → ℂ} {c κ : ℝ} {m : ℕ}
    (h1 : ∀ (x y : ℂ) (N : ℕ), IsAlgebraic (w297251 t) x → IsAlgebraic (w297251 t) y →
      (minpoly (w297251 t) x).natDegree ≤ m → (minpoly (w297251 t) y).natDegree ≤ m →
        ¬ w974330 x → w528275 N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ))
    (h2 : ∀ x : ℂ, IsAlgebraic (w297251 t) x → (minpoly (w297251 t) x).natDegree ≤ m → w974330 x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ w528275 N x x)
    {n : ℕ} {x : Fin n → ℂ}
    (w795580 : ∀ a, IsAlgebraic (w297251 t) (x a) ∧ (minpoly (w297251 t) (x a)).natDegree ≤ m)
    {i k : Fin n} (h : w390237 x i k) : ∃ N : ℕ, (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ v667774 N x i k := by
  unfold w390237 at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN2, w729679, hm⟩ := h2 _ (w795580 i).1 (w795580 i).2 h
    exact ⟨N, w729679, hm, fun _ => hN2⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, h1 _ _ N (w795580 i).1 (w795580 k).1 (w795580 i).2 (w795580 k).2 h.1 hN, hN,
      fun h' => (hik h').elim⟩

theorem v578396 {C0 c c0 κ d : ℝ} (hκ : 1 ≤ κ) (hc : 1 ≤ c) (hc0 : 1 ≤ c0) (hd : 1 ≤ d)
    (h : d ≤ C0 * (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ))) :
    d ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) ^ 2 := by
  have w336326 : 0 < κ := by linarith
  have e1 : (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ)) =
      c ^ (1 / (4 * κ)) * (c0 ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity),
      show 2 * κ * (1 / (4 * κ)) = (1 / 2 : ℝ) by field_simp; ring,
      Real.mul_rpow (by linarith) (by linarith)]
  rw [e1] at h
  have hs : (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hs0 : 0 < d ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h' : (d ^ (1 / 2 : ℝ)) ^ 2 ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := by
    rw [hs]
    calc d ≤ _ := h
      _ = _ := by ring
  have h3 : d ^ (1 / 2 : ℝ) ≤ C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ) := by nlinarith
  rw [← hs]
  exact pow_le_pow_left₀ hs0.le h3 2

end w066518

open w066518 in
theorem w596762 (w821773 : v739701) (w736210 : w400965) (hG : w099071.G.w847895) (w513829 : w099071.J.w935334) (w377638 : w859593)
    (hL : w883914) (hT : w150965) : w811879 := by
  intro A B hA hU K _ _ _ n p hp hdim i k i' k' w713276 w790653
  obtain ⟨r, t, ht, K0, hK0, hσ⟩ := hT K n p
  obtain ⟨κ, hκ, w569935⟩ := hL B
  obtain ⟨c, hc, hLc⟩ := w569935 A hA hU
  have w336326 : 0 < κ := by linarith
  obtain ⟨C0, w819175⟩ := w377638 K n p hp hdim i k i' k' w713276 w790653 (1 / (4 * κ)) (by positivity)
  have hc0 : 1 ≤ Module.finrank (w297251 t) K0 := Module.finrank_pos
  haveI : CharZero K0 := RingHom.charZero (algebraMap K0 ℂ)
  refine (w819175 (max 1 (c * ((Module.finrank (w297251 t) K0 : ℝ) *
      (C0 * c ^ (1 / (4 * κ)) * (Module.finrank (w297251 t) K0 : ℝ) ^ (1 / 2 : ℝ)) ^ 2) ^ (2 * κ)))
      (le_max_left _ _)).1.subset ?_
  rintro x ⟨hx, h1, h2⟩
  obtain ⟨N, r1⟩ := w068569 w513829 h1
  obtain ⟨N', r2⟩ := w068569 w513829 h2
  have hx0 : x ∈ w290948 p i k i' k' (max 1 (max (N : ℝ) N')) :=
    ⟨hx, N, N', (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _), r1, r2⟩
  have halg : ∀ a, IsAlgebraic K0 (x a) :=
    w521246 w821773 hG hσ (w819175 _ (le_max_left _ _)).1 hx0
  haveI w995398 : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro y ⟨a, rfl⟩; exact (halg a).isIntegral)
  have hd : 1 ≤ Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    Module.finrank_pos
  have w795580 := fun a => w242273 K0 (IntermediateField.adjoin K0 (Set.range x)) (x a)
    (IntermediateField.subset_adjoin K0 _ ⟨a, rfl⟩)
  obtain ⟨w831488, hL2⟩ := hLc r t ht (Module.finrank (w297251 t) K0 *
    Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)))
  obtain ⟨M, hM, s1⟩ := w687889 w831488 hL2 w795580 h1
  obtain ⟨M', hM', s2⟩ := w687889 w831488 hL2 w795580 h2
  set c0 := Module.finrank (w297251 t) K0 with w312233
  set d := Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) with w257869
  have hcd : (1 : ℝ) ≤ ((c0 * d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have w144392 : 1 ≤ c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ) :=
    one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hcd (by linarith))
  have hxd : x ∈ w290948 p i k i' k' (c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ)) :=
    ⟨hx, M, M', hM, hM', s1, s2⟩
  have hcard := v728609 w736210 hG hσ (w819175 _ w144392).1 hxd
  have hb : (d : ℝ) ≤ C0 * (c * ((c0 : ℝ) * d) ^ (2 * κ)) ^ (1 / (4 * κ)) := by
    have h3 := (Nat.cast_le.2 hcard).trans (w819175 _ w144392).2
    rwa [Nat.cast_mul] at h3
  have w811978 := v578396 hκ hc (by exact_mod_cast hc0) (by exact_mod_cast hd) hb
  refine w738547 p i k i' k' ?_ hxd
  refine le_trans ?_ (le_max_right _ _)
  push_cast
  gcongr

theorem w325480 : w779692 := fun w821773 w736210 hG w513829 w377638 hL hT =>
  w596762 w821773 w736210 hG w513829 w377638 hL hT

end w099071.C
