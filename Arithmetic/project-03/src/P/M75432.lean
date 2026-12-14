module
public import P.M55670
import P.M88644

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w439130.V.w618655 w439130.w250134.w618655

private theorem w432439 {σ : Type} (z : σ → ℤ) (p : MvPolynomial σ ℤ) :
    aeval (fun i => (z i : ℚ)) p = (eval z p : ℚ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w955726 {σ S : Type} [CommRing S] (f : ℤ →+* S)
    (p : MvPolynomial σ ℤ) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

private theorem w797177 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.totalDegree ≤ d) : P.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  have hmaps : ∀ m ∈ P.support,
      (fun i => m i) ∈ Fintype.piFinset fun _ : σ => Finset.range (d + 1) := by
    intro m hm
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_trans ?_ ((le_totalDegree hm).trans hP)
    by_cases hi : m i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
  calc P.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (d + 1)).card :=
        Finset.card_le_card_of_injOn (fun m => fun i => m i) (fun m hm => hmaps m hm)
          (fun m _ m' _ h => Finsupp.ext fun i => congrFun h i)
    _ = (d + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

private theorem w119242 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {d c n g : ℕ}
    (hcard : Fintype.card σ ≤ n) (w795580 : P.totalDegree ≤ d) (hc : ∀ a, |P.coeff a| ≤ c)
    (w375690 : d ≤ g) (hnorm : c * (d + 1) ^ n ≤ 2 ^ g) : v992012 g P := by
  refine ⟨w795580.trans w375690, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, c :=
        Finset.sum_le_sum fun a _ => by
          have h := hc a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
    _ = P.support.card * c := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (d + 1) ^ n * c := Nat.mul_le_mul_right _
        ((w797177 w795580).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard))
    _ ≤ 2 ^ g := by rw [Nat.mul_comm]; exact hnorm

private theorem w463019 (m d n : ℕ) : m * (d + 1) ^ n ≤ 2 ^ (m + d * n) := by
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self _)

private theorem w792853 {σ : Type} {g g' k : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (k * g + g') (P ^ k * Q) :=
  (w951798 σ σ (k * g) g' (P ^ k) Q).2.2.2.2.2.2.1
    ((w951798 σ σ g g P P).2.2.2.2.2.2.2.1 hP k) hQ

private theorem w175792 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

theorem w086310 : w673046 := by
  intro G₁ G₂ T w201609 w186936 w877461 w326255 w065958 ι κ _ _ _ ρ D N hρ w797783 w058356 z hz hDz
  obtain ⟨w179842, w826264, w691115⟩ := hρ
  obtain ⟨g₀, hg₀⟩ : ∃ g, g = w310269 N := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = w988167 (G₁ g₀) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = T s₁ * (N + 1) := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g, g = (a + 1) * (s₁ + 1) * (g₀ + 1) + 2 := ⟨_, rfl⟩
  have hsize : w969047 G₁ G₂ T N = s₁ + G₂ g₂ ^ N * 2 ^ s₁ := by
    subst hg₀ hs₁ ha hg₂; rfl
  rw [hsize]
  have w829745 : N ≤ g₀ := by rw [hg₀, w310269]; nlinarith
  have w120569 : 2 * N + 1 ≤ g₀ := by rw [hg₀, w310269]; nlinarith
  have w131177 : g₀ ≤ g₂ := by
    rw [hg₂]; nlinarith [Nat.zero_le (a * s₁ * g₀), Nat.zero_le (a * g₀), Nat.zero_le (s₁ * g₀)]
  have w949923 : N * (N + 1) ^ N ≤ 2 ^ g₀ :=
    (w463019 N N N).trans
      (Nat.pow_le_pow_right two_pos (by rw [hg₀, w310269]; nlinarith))
  have w391614 : G₁ g₀ ≤ s₁ := by
    rw [hs₁, w988167]; exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ two_pos)
  have w139425 : s₁ + s₁ * N ≤ g₂ := by
    have h1 : s₁ * (N + 1) ≤ (s₁ + 1) * (g₀ + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.succ_le_succ w829745)
    have h2 : (s₁ + 1) * (g₀ + 1) ≤ (a + 1) * (s₁ + 1) * (g₀ + 1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [hg₂]; nlinarith
  have w327851 : a * G₁ g₀ + g₀ ≤ g₂ := by
    have := Nat.mul_le_mul_left a w391614
    rw [hg₂]
    nlinarith [Nat.zero_le (a * s₁ * g₀), Nat.zero_le (a * g₀), Nat.zero_le (s₁ * g₀)]
  have w759598 : ∀ j, v992012 g₀ (ρ j) := fun j =>
    w119242 w179842 (w691115 j).1 (w691115 j).2 w829745 w949923
  have w634891 : v992012 g₀ D := w119242 w179842 w797783 w058356 w829745 w949923
  obtain ⟨𝒟, w374208, w766304⟩ := w186936 ι ℚ g₀ (Set.range ρ) D (fun i => (z i : ℚ))
    (w179842.trans w829745) (by rintro _ ⟨j, rfl⟩; exact w759598 j) w634891
    (by rintro _ ⟨j, rfl⟩; rw [w432439, hz j, Int.cast_zero])
    (by rw [w432439]; exact_mod_cast hDz)
  obtain ⟨V₀, w957075, w476544, w923373⟩ := w877461 ι 𝒟 (G₁ g₀) w374208
  rw [← hs₁] at w957075
  have w307406 : ∀ (S : Type) [Field S] (x : ι → S), (∀ i, aeval x (V₀.eqn i) = 0) →
      aeval x V₀.Δ ≠ 0 → ∀ j, aeval x (ρ j) = 0 := by
    intro S _ x hx hΔ j
    have hrel : w922406 (Set.range 𝒟.rel) x := by
      rintro _ ⟨l, rfl⟩
      have hle : Ideal.span (Set.range V₀.eqn) ≤
          RingHom.ker (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S) := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (hx i)
      exact RingHom.mem_ker.mp (hle (by rw [w923373]; exact Ideal.subset_span ⟨l, rfl⟩))
    exact w766304.inside S x hrel (by rwa [← w476544]) _ ⟨j, rfl⟩
  have w473490 : ∀ j, ∃ y : V₀.dependent → MvPolynomial ι ℚ,
      map (Int.castRingHom ℚ) (V₀.Δ ^ a * ρ j) =
        ∑ i, map (Int.castRingHom ℚ) (V₀.eqn i) * y i := by
    intro j
    obtain ⟨c, -, hc⟩ := w326255 ι V₀ s₁ w957075 ℚ (map (Int.castRingHom ℚ) (ρ j)) (by
      intro S _ _ x hx hΔ
      rw [← algebraMap_int_eq, aeval_map_algebraMap]
      exact w307406 S x hx hΔ j)
    set e := T s₁ * ((map (Int.castRingHom ℚ) (ρ j)).totalDegree + 1) with w878028
    have he : e ≤ a := by
      rw [w878028, ha]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ ((w955726 _ _).trans (w691115 j).1))
    have w462571 : map (Int.castRingHom ℚ) V₀.Δ ^ a =
        map (Int.castRingHom ℚ) V₀.Δ ^ (a - e) * map (Int.castRingHom ℚ) V₀.Δ ^ e := by
      rw [← pow_add, Nat.sub_add_cancel he]
    refine ⟨fun i => map (Int.castRingHom ℚ) V₀.Δ ^ (a - e) * c i, ?_⟩
    rw [map_mul, map_pow, w462571, mul_assoc, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have w793017 : Fintype.card ι + Fintype.card Unit + Fintype.card V₀.dependent ≤ g₂ := by
    rw [Fintype.card_unit, Fintype.card_coe]
    have := V₀.dependent.card_le_univ
    omega
  have w938790 : ∀ i, v992012 g₂ (V₀.eqn i) := fun i =>
    w119242 w179842 (w957075.2.1 i).1 (w957075.2.1 i).2 (by omega)
      ((w463019 s₁ s₁ N).trans (Nat.pow_le_pow_right two_pos w139425))
  have w224255 : ∀ j, v992012 g₂ (V₀.Δ ^ a * ρ j) := fun j => by
    rw [w476544]; exact w175792 w327851 (w792853 w374208.w792418 (w759598 j))
  have w050337 : ∀ j, ∃ (M : ℕ) (y : V₀.dependent → MvPolynomial ι ℤ), 0 < M ∧ M ≤ G₂ g₂ ∧
      ∑ i, V₀.eqn i * y i = M • (V₀.Δ ^ a * ρ j) := by
    intro j
    obtain ⟨y, hy⟩ := w473490 j
    obtain ⟨M, x, w646646, hM, -, hx⟩ := w065958 g₂ ι Unit V₀.dependent
      (Matrix.of fun _ i => V₀.eqn i) (fun _ => V₀.Δ ^ a * ρ j)
      ⟨w793017, fun _ i => w938790 i⟩ (fun _ => w224255 j) ⟨y, funext fun _ => by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Function.comp_apply]
        exact hy.symm⟩
    refine ⟨M, x, w646646, hM, ?_⟩
    have := congrFun hx ()
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply] using this
  choose M y w646646 hM hy using w050337
  have w704251 : (∏ j, M j) * s₁ ≤ s₁ + G₂ g₂ ^ N * 2 ^ s₁ := by
    by_cases hG : G₂ g₂ = 0
    · have h1 : ∏ j, M j = 1 := Finset.prod_eq_one fun j _ => by
        have := w646646 j; have := hM j; omega
      rw [h1]; omega
    · have h1 : ∏ j, M j ≤ G₂ g₂ ^ N :=
        calc ∏ j, M j ≤ ∏ _j : κ, G₂ g₂ :=
              Finset.prod_le_prod fun j _ => hM j
          _ = G₂ g₂ ^ Fintype.card κ := by rw [Finset.prod_const, Finset.card_univ]
          _ ≤ G₂ g₂ ^ N := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hG) w826264
      calc (∏ j, M j) * s₁ ≤ G₂ g₂ ^ N * 2 ^ s₁ :=
            Nat.mul_le_mul h1 Nat.lt_two_pow_self.le
        _ ≤ s₁ + G₂ g₂ ^ N * 2 ^ s₁ := Nat.le_add_left _ _
  have w360177 : ∀ i, eval z (V₀.eqn i) = 0 := by
    intro i
    have hle : Ideal.span (Set.range 𝒟.rel) ≤
        RingHom.ker (aeval (fun l => (z l : ℚ)) : MvPolynomial ι ℤ →ₐ[ℤ] ℚ) := by
      rw [Ideal.span_le]; rintro _ ⟨l, rfl⟩; exact RingHom.mem_ker.mpr (w766304.zero _ ⟨l, rfl⟩)
    have h := RingHom.mem_ker.mp (hle (by rw [← w923373]; exact Ideal.subset_span ⟨i, rfl⟩))
    rw [w432439] at h
    exact_mod_cast h
  have w332046 : eval z V₀.Δ ≠ 0 := by
    have h := w766304.ne_zero
    rw [← w476544, w432439] at h
    exact_mod_cast h
  refine ⟨⟨V₀.dependent, V₀.eqn, C ((∏ j, M j : ℕ) : ℤ) * V₀.Δ,
    V₀.w245440.trans (dvd_mul_left _ _)⟩, ?_, w360177, ?_, ?_⟩
  · refine ⟨w957075.1.trans (Nat.le_add_right _ _), fun i => ⟨(w957075.2.1 i).1.trans
      (Nat.le_add_right _ _), fun m => le_trans ((w957075.2.1 i).2 m)
        (by exact_mod_cast Nat.le_add_right s₁ _)⟩, ?_, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact w957075.2.2.1.trans (Nat.le_add_right _ _)
    · intro m
      dsimp only
      rw [coeff_C_mul, abs_mul, Nat.abs_cast]
      calc ((∏ j, M j : ℕ) : ℤ) * |V₀.Δ.coeff m| ≤ ((∏ j, M j : ℕ) : ℤ) * (s₁ : ℤ) :=
            mul_le_mul_of_nonneg_left (w957075.2.2.2 m) (Nat.cast_nonneg _)
        _ ≤ _ := by exact_mod_cast w704251
  · dsimp only
    rw [eval_mul, eval_C]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => (w646646 j).ne'))
      w332046
  · intro R _ x hx hΔ
    dsimp only at hx hΔ
    rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hΔ
    obtain ⟨w577635, w904687⟩ := IsUnit.mul_iff.mp hΔ
    have w344452 : ∀ j, IsUnit (M j : R) := fun j =>
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem M (Finset.mem_univ j))) w577635
    refine ⟨fun j => ?_, isUnit_of_dvd_unit (map_dvd (aeval x) (by rw [w476544]; exact w766304.dvd)) w904687⟩
    have h := congrArg (aeval x) (hy j)
    simp only [map_sum, map_mul, map_pow, hx, zero_mul, Finset.sum_const_zero,
      nsmul_eq_mul, map_natCast] at h
    rw [← mul_assoc] at h
    exact ((w344452 j).mul (w904687.pow a)).mul_right_eq_zero.mp h.symm

end w439130.w611278
