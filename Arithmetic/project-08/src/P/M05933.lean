module
public import P.M59607

@[expose] public section

namespace w387988.w415055

open w351061 Real PowerSeries Matrix

def w147340 (n : ℕ) : ℕ := 6 * (3 * n + 1).factorial

noncomputable def w610043 (P : ℕ → Polynomial ℤ) (M : ℕ) : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun n => Polynomial.C (((w147340 M / w147340 n) ^ (100 * n) : ℕ) : ℤ) * P n

noncomputable def w816328 (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) :
    (Polynomial ℤ)⟦X⟧ :=
  (C (Polynomial.C j₀) + C (Polynomial.C ((w147340 M : ℤ) ^ 100)) * X) ^ k.1 *
    (C (Polynomial.C j₀) + w610043 P M) ^ k.2

noncomputable def w813277 (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) :
    Polynomial ℤ :=
  coeff m (w816328 P M j₀ k)

noncomputable def w635422 (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ) (m : ℕ) :
    Polynomial ℤ :=
  ∑ i ∈ Finset.range (m + 1), Polynomial.C (w.coeff i * (p : ℤ) ^ (h * (m - i))) *
    (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (2 * h * i)

noncomputable def w150366 (m : ℕ) (f : ℂ⟦X⟧) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), ‖coeff n f‖

def w688126 (M : ℕ) : ℕ :=
  1728 + w147340 M ^ 100 + (M + 1) ^ 2 * w147340 M ^ (300 * M)

theorem w466442 {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f * g)).natDegree ≤ n := by
  rw [coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  refine (Polynomial.natDegree_mul_le).trans ?_
  have := hf x.1
  have := hg x.2
  omega

theorem w423662 {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f + g)).natDegree ≤ n := by
  rw [map_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hf n) (hg n))

theorem w974885 {f : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (k n : ℕ) :
    (coeff n (f ^ k)).natDegree ≤ n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih => rw [pow_succ]; exact w466442 ih hf n

theorem w030659 (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C]
  split_ifs <;> simp

theorem w139300 (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) * X : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C_mul, coeff_X]
  split_ifs <;> simp

theorem w769593 (P : ℕ → Polynomial ℤ) (hP : ∀ n, (P n).natDegree ≤ n)
    (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) : (w813277 P M j₀ k m).natDegree ≤ m := by
  have hs : ∀ n, (coeff n (w610043 P M)).natDegree ≤ n := fun n => by
    rw [w610043, coeff_mk]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hP n)
  exact w466442
    (w974885 (w423662 (w030659 j₀)
      (w139300 _)) _)
    (w974885 (w423662 (w030659 j₀) hs) _) m

theorem w323115 {K : Type} [Field K] (t r : K) : rescale t (C r) = C r := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem w154144 {K : Type} [Field K] [CharZero K] (D : ℕ)
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) (x y : K⟦X⟧) :
    MvPolynomial.aeval ![x, y] (w385320 D c) =
      ∑ k, C (c k : K) * x ^ (k.1 : ℕ) * y ^ (k.2 : ℕ) := by
  simp only [w385320, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, PowerSeries.algebraMap_apply]
  rfl

theorem w937580 (P : ℕ → Polynomial ℤ) (M D : ℕ) (j₀ : ℤ)
    {K : Type} [Field K] [CharZero K] (u : K) (φ : K⟦X⟧)
    (hφ : ∀ n < M, ((w147340 n : ℕ) : K) ^ (100 * n) * coeff n φ = Polynomial.aeval u (P n))
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) :
    (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (w385320 D c) ↔
      ∀ m < M, ∑ k, (c k : K) * Polynomial.aeval u (w813277 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) = 0 := by
  classical
  have w914767 : ((w147340 M : ℕ) : K) ≠ 0 := by
    have : 0 < w147340 M := by unfold w147340; positivity
    exact_mod_cast this.ne'
  set g : K := ((w147340 M : ℕ) : K) ^ 100 with hg
  have hg0 : g ≠ 0 := pow_ne_zero _ w914767
  set t : K := g⁻¹ with ht
  have w846707 : t ≠ 0 := inv_ne_zero hg0
  have w111155 : t * g = 1 := inv_mul_cancel₀ hg0
  have key : ∀ n, t ^ n * ((w147340 M : ℕ) : K) ^ (100 * n) = 1 := by
    intro n
    rw [pow_mul, ← hg, ← mul_pow, w111155, one_pow]
  set ev : Polynomial ℤ →+* K := (Polynomial.aeval u : Polynomial ℤ →ₐ[ℤ] K).toRingHom with w000881
  have w887566 : ∀ z : ℤ, ev (Polynomial.C z) = (z : K) := by
    intro z; simp [w000881]
  set ψ : K⟦X⟧ := PowerSeries.map ev (w610043 P M) with hψ
  have h1 : (X : K⟦X⟧) ^ M ∣ φ - rescale t ψ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, coeff_rescale, hψ, coeff_map, w610043, coeff_mk, map_mul, w887566]
    have w157548 : w147340 n ∣ w147340 M := by
      simp only [w147340]
      exact Nat.mul_dvd_mul_left 6 (Nat.factorial_dvd_factorial (by omega))
    have hcast : ((w147340 M / w147340 n : ℕ) : K) * (w147340 n : K) = w147340 M := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel w157548]
    have w239979 : ev (P n) = Polynomial.aeval u (P n) := rfl
    rw [w239979, ← hφ n hn]
    have hfin : t ^ n * (((w147340 M / w147340 n : ℕ) : K) ^ (100 * n) *
        ((w147340 n : K) ^ (100 * n) * coeff n φ)) = coeff n φ := by
      rw [← mul_assoc (((w147340 M / w147340 n : ℕ) : K) ^ (100 * n)), ← mul_pow, hcast,
        ← mul_assoc,
        key, one_mul]
    simp only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] at hfin ⊢
    rw [hfin, sub_self]
  have h2 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (w385320 D c) -
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (w385320 D c) := by
    rw [w154144, w154144, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    refine h1.trans ?_
    have := sub_dvd_pow_sub_pow (C (j₀ : K) + φ) (C (j₀ : K) + rescale t ψ) (k.2 : ℕ)
    rwa [add_sub_add_left_eq_sub] at this
  have h3 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (w385320 D c) ↔
      (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (w385320 D c) := by
    constructor
    · intro hb
      have := dvd_sub hb h2
      rwa [sub_sub_cancel] at this
    · intro hc
      have := dvd_add h2 hc
      rwa [sub_add_cancel] at this
  set F : K⟦X⟧ := ∑ k : Fin (D + 1) × Fin (D + 1),
    C (c k : K) * PowerSeries.map ev (w816328 P M j₀ ((k.1 : ℕ), (k.2 : ℕ))) with hF
  have hmono : ∀ k : ℕ × ℕ, PowerSeries.map ev (w816328 P M j₀ k) =
      (C (j₀ : K) + C g * X) ^ k.1 * (C (j₀ : K) + ψ) ^ k.2 := by
    intro k
    simp only [w816328, map_mul, map_pow, map_add, PowerSeries.map_C, PowerSeries.map_X, w887566,
      hψ]
    congr 3
    simp [hg]
  have h4 : rescale t F =
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (w385320 D c) := by
    rw [w154144, hF, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hX : C g * (C t * X) = (X : K⟦X⟧) := by
      rw [← mul_assoc, ← map_mul, mul_comm g t, w111155, map_one, one_mul]
    rw [hmono]
    simp only [map_mul, map_pow, map_add, w323115, rescale_X, hX]
    ring
  rw [h3, ← h4, PowerSeries.X_pow_dvd_iff]
  refine forall₂_congr fun m _ => ?_
  rw [coeff_rescale, hF, map_sum]
  simp only [coeff_C_mul, coeff_map]
  rw [mul_eq_zero, or_iff_right (pow_ne_zero _ w846707)]
  rfl

theorem w994496 {K : Type} [Field K] (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ)
    (m : ℕ) (hw : w.natDegree ≤ m) (θ : K) (hp : (p : K) ≠ 0) :
    (p : K) ^ (h * m) * Polynomial.aeval (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h) w =
      Polynomial.aeval θ (w635422 p h a b w m) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hw), Finset.mul_sum]
  simp only [w635422, map_sum, map_mul, map_pow, map_add, Polynomial.aeval_X,
    eq_intCast, map_intCast, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have w462571 : (p : K) ^ (h * m) = (p : K) ^ (h * (m - i)) * ((p : K) ^ h) ^ i := by
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [← Nat.mul_add, Nat.sub_add_cancel hi']
  have hph : ((p : K) ^ h) ^ i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp)
  rw [zsmul_eq_mul, w462571, div_pow, ← pow_mul, ← pow_mul]
  field_simp

theorem w347317 {K : Type} [CommRing K] (mp R : Polynomial ℤ)
    (hmp : mp.Monic) (w754397 : mp.natDegree = 2) (θ : K) (hθ : Polynomial.aeval θ mp = 0) :
    Polynomial.aeval θ R = ((R %ₘ mp).coeff 0 : K) + ((R %ₘ mp).coeff 1 : K) * θ := by
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root hθ]
  have w795580 : (R %ₘ mp).degree ≤ 1 := by
    have w713276 : mp ≠ 1 := by
      rintro rfl
      simp at w754397
    have h1 := Polynomial.natDegree_modByMonic_lt R hmp w713276
    have h2 : (R %ₘ mp).natDegree ≤ 1 := by omega
    simpa using Polynomial.degree_le_of_natDegree_le h2
  conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one w795580]
  simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
  ring

theorem w380923 (mp R : Polynomial ℤ) (hmp : mp.Monic)
    (w754397 : mp.natDegree = 2) (w178794 : ℂ) (w103763 : Polynomial.aeval w178794 mp = 0)
    (w439383 : 1 / 2 ≤ |w178794.im|) (w602897 : ‖w178794‖ = 1) :
    |((R %ₘ mp).coeff 0 : ℝ)| ≤ 3 * ‖Polynomial.aeval w178794 R‖ ∧
      |((R %ₘ mp).coeff 1 : ℝ)| ≤ 3 * ‖Polynomial.aeval w178794 R‖ := by
  have key := w347317 mp R hmp w754397 w178794 w103763
  set z := Polynomial.aeval w178794 R
  set α := (R %ₘ mp).coeff 0
  set β := (R %ₘ mp).coeff 1
  have w588651 : z.im = (β : ℝ) * w178794.im := by rw [key]; simp
  have hβ : |(β : ℝ)| ≤ 2 * ‖z‖ := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    rw [w588651, abs_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left w439383 (abs_nonneg (β : ℝ))]
  have hα : |(α : ℝ)| ≤ 3 * ‖z‖ := by
    have hz : (α : ℂ) = z - β * w178794 := by rw [key]; ring
    calc |(α : ℝ)| = ‖(α : ℂ)‖ := (Complex.norm_intCast α).symm
      _ = ‖z - β * w178794‖ := by rw [hz]
      _ ≤ ‖z‖ + ‖(β : ℂ) * w178794‖ := norm_sub_le _ _
      _ = ‖z‖ + |(β : ℝ)| := by rw [norm_mul, w602897, mul_one, Complex.norm_intCast]
      _ ≤ 3 * ‖z‖ := by linarith
  exact ⟨hα, hβ.trans (by linarith [norm_nonneg z])⟩

theorem w009352 (m : ℕ) (f g : ℂ⟦X⟧) :
    w150366 m (f * g) ≤ w150366 m f * w150366 m g := by
  unfold w150366
  have hdisj : ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun n => Finset.HasAntidiagonal.antidiagonal n) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxa hxb
    exact hab (hxa.symm.trans hxb)
  calc ∑ n ∈ Finset.range (m + 1), ‖coeff n (f * g)‖
      ≤ ∑ n ∈ Finset.range (m + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
        gcongr with n hn
        rw [coeff_mul]
        exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => norm_mul _ _))
    _ = ∑ x ∈ (Finset.range (m + 1)).biUnion (fun n => Finset.HasAntidiagonal.antidiagonal n),
          ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ x ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
          obtain ⟨n, hn, hx⟩ := hx
          simp only [Finset.mem_product, Finset.mem_range]
          omega
        · intros; positivity
    _ = _ := by rw [Finset.sum_product, Finset.sum_mul_sum]

lemma w915947 {f : Polynomial ℤ} {c : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ c)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Polynomial.aeval z f‖ ≤ (f.natDegree + 1) * c := by
  rw [Polynomial.aeval_eq_sum_range]
  calc _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i • z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), c := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [zsmul_eq_mul, norm_mul, norm_pow]
        calc _ ≤ |(f.coeff i : ℝ)| * 1 := by
              gcongr
              · simp [Complex.norm_intCast]
              · exact pow_le_one₀ (norm_nonneg _) hz
          _ ≤ c := by simpa using hc i
    _ = _ := by simp

noncomputable abbrev w466184 (u : ℂ) : (Polynomial ℤ)⟦X⟧ →+* ℂ⟦X⟧ :=
  PowerSeries.map (Polynomial.aeval u).toRingHom

lemma w462722 (m : ℕ) (f : ℂ⟦X⟧) : 0 ≤ w150366 m f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma w007936 {m n : ℕ} (h : n ≤ m) (f : ℂ⟦X⟧) :
    ‖coeff n f‖ ≤ w150366 m f :=
  Finset.single_le_sum (f := fun n => ‖coeff n f‖) (fun _ _ => norm_nonneg _)
    (show n ∈ Finset.range (m + 1) from Finset.mem_range.mpr (by omega))

lemma w408114 (m : ℕ) (f g : ℂ⟦X⟧) :
    w150366 m (f + g) ≤ w150366 m f + w150366 m g := by
  unfold w150366
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [map_add]; exact norm_add_le _ _

lemma w789738 (m : ℕ) (a : ℂ) : w150366 m (C a) = ‖a‖ := by
  unfold w150366
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [coeff_C, hn]
  · intro h; simp at h

lemma w687005 (m : ℕ) (a : ℂ) : w150366 m (C a * X) ≤ ‖a‖ := by
  unfold w150366
  calc _ ≤ ∑ n ∈ Finset.range (m + 2), ‖coeff n (C a * X)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
          fun _ _ _ => norm_nonneg _
    _ = ‖coeff 1 (C a * X)‖ := by
        refine Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)) fun n _ hn => ?_
        simp [coeff_C_mul, coeff_X, hn]
    _ = ‖a‖ := by simp

lemma w895931 (m : ℕ) : w150366 m (1 : ℂ⟦X⟧) = 1 := by
  rw [← map_one (C (R := ℂ)), w789738, norm_one]

lemma w421027 (m : ℕ) (f : ℂ⟦X⟧) (k : ℕ) :
    w150366 m (f ^ k) ≤ w150366 m f ^ k := by
  induction k with
  | zero => simp [w895931]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w009352 m _ _).trans
      (mul_le_mul_of_nonneg_right ih (w462722 m f))

lemma w397058 (n : ℕ) : 1 ≤ w147340 n := by
  unfold w147340; have := Nat.factorial_pos (3 * n + 1); omega

lemma w219918 {n M : ℕ} (h : n ≤ M) : w147340 n ≤ w147340 M := by
  unfold w147340
  exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))

lemma w175085 {n M : ℕ} (hn : n ≤ M) :
    (w147340 M / w147340 n) ^ (100 * n) * ((n + 1) * w147340 n ^ (200 * n)) ≤
      (M + 1) * w147340 M ^ (300 * M) := by
  have hc := w397058 M
  calc _ ≤ w147340 M ^ (100 * n) * ((M + 1) * w147340 M ^ (200 * n)) := by
        gcongr
        all_goals first | exact Nat.div_le_self _ _ | omega | exact w219918 hn
    _ ≤ w147340 M ^ (100 * M) * ((M + 1) * w147340 M ^ (200 * M)) := by
        gcongr
    _ = (M + 1) * w147340 M ^ (300 * M) := by ring_nf

theorem w343142 (P : ℕ → Polynomial ℤ)
    (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (w625322 : ∀ n i, ((P n).coeff i).natAbs ≤ w147340 n ^ (200 * n))
    (M : ℕ) (j₀ : ℤ) (w095346 : |j₀| ≤ 1728) (D : ℕ) (k : ℕ × ℕ) (w578897 : k.1 ≤ D) (w053627 : k.2 ≤ D)
    (m : ℕ) (hm : m < M) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖Polynomial.aeval u (w813277 P M j₀ k m)‖ ≤ (w688126 M : ℝ) ^ (2 * D) := by
  have hc1 : (1 : ℝ) ≤ w147340 M := by exact_mod_cast w397058 M
  have hc0 : (0 : ℝ) ≤ w147340 M := zero_le_one.trans hc1
  have w142671 := pow_nonneg hc0 100
  have w155621 := pow_nonneg hc0 (300 * M)
  have hB1 : (1 : ℝ) ≤ w688126 M := by
    unfold w688126; push_cast; nlinarith
  have hj : ‖((j₀ : ℤ) : ℂ)‖ ≤ 1728 := by rw [Complex.norm_intCast]; exact_mod_cast w095346
  have hg : ∀ a : ℤ, (Polynomial.aeval u).toRingHom (Polynomial.C a) = (a : ℂ) := by
    intro a; simp
  have h1 : w150366 m (w466184 u (C (Polynomial.C j₀) +
      C (Polynomial.C ((w147340 M : ℤ) ^ 100)) * X)) ≤ w688126 M := by
    rw [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, hg, hg]
    calc _ ≤ _ := w408114 m _ _
      _ ≤ 1728 + (w147340 M : ℝ) ^ 100 := by
          rw [w789738]
          gcongr
          refine (w687005 m _).trans (le_of_eq ?_)
          push_cast; rw [norm_pow, Complex.norm_natCast]
      _ ≤ w688126 M := by
          unfold w688126; push_cast; nlinarith
  have w220495 : ∀ n ≤ m, ‖coeff n (w466184 u (w610043 P M))‖ ≤
      ((M + 1) * w147340 M ^ (300 * M) : ℕ) := by
    intro n hn
    rw [PowerSeries.coeff_map, w610043, coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, eq_intCast, Int.cast_natCast,
      norm_mul]
    have w773064 : ‖Polynomial.aeval u (P n)‖ ≤ (n + 1) * (w147340 n ^ (200 * n) : ℕ) := by
      calc _ ≤ ((P n).natDegree + 1) * ((w147340 n ^ (200 * n) : ℕ) : ℝ) :=
            w915947 (fun i => by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast w625322 n i) hu.le
        _ ≤ _ := by gcongr; exact_mod_cast hPdeg n
    calc _ ≤ (((w147340 M / w147340 n) ^ (100 * n) : ℕ) : ℝ) *
          ((n + 1) * (w147340 n ^ (200 * n) : ℕ)) := by
          gcongr
          all_goals simp [map_natCast]
      _ ≤ _ := by exact_mod_cast w175085 (M := M) (n := n) (by omega)
  have h2 : w150366 m (w466184 u (C (Polynomial.C j₀) + w610043 P M)) ≤ w688126 M := by
    rw [map_add, PowerSeries.map_C, hg]
    calc _ ≤ _ := w408114 m _ _
      _ ≤ 1728 + ((M + 1) * ((M + 1) * w147340 M ^ (300 * M) : ℕ) : ℝ) := by
          rw [w789738]
          gcongr
          unfold w150366
          calc _ ≤ ∑ n ∈ Finset.range (m + 1), (((M + 1) * w147340 M ^ (300 * M) : ℕ) : ℝ) :=
                Finset.sum_le_sum fun n hn => w220495 n (by simp at hn; omega)
            _ = (m + 1) * (((M + 1) * w147340 M ^ (300 * M) : ℕ) : ℝ) := by simp
            _ ≤ _ := by gcongr
      _ ≤ w688126 M := by
          unfold w688126; push_cast; nlinarith
  have hF : Polynomial.aeval u (w813277 P M j₀ k m) =
      coeff m (w466184 u (w816328 P M j₀ k)) := by
    rw [PowerSeries.coeff_map]; rfl
  rw [hF, w816328, map_mul (w466184 u), map_pow (w466184 u), map_pow (w466184 u)]
  calc _ ≤ w150366 m _ := w007936 le_rfl _
    _ ≤ _ := w009352 m _ _
    _ ≤ (w688126 M : ℝ) ^ k.1 * (w688126 M : ℝ) ^ k.2 := by
        gcongr
        · exact w462722 _ _
        · exact (w421027 m _ _).trans (pow_le_pow_left₀ (w462722 _ _) h1 _)
        · exact (w421027 m _ _).trans (pow_le_pow_left₀ (w462722 _ _) h2 _)
    _ ≤ (w688126 M : ℝ) ^ D * (w688126 M : ℝ) ^ D := by
        gcongr
    _ = _ := by ring

theorem w078479 (M D : ℕ) (hM : M ≤ 10 ^ 16) (hD : D ≤ 10 ^ 9) :
    3 * w688126 M ^ (2 * D) ≤ 2 ^ 2 ^ 160 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ 160 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 3 * 10 ^ 16 + 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 300 * 10 ^ 16 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 * 10 ^ 9 := ⟨_, rfl⟩
  rw [← hT]
  have hMN : 3 * M + 1 ≤ N := by omega
  have w776203 : 3 * M + 1 ≤ 2 ^ 55 := by omega
  have hf : (3 * M + 1).factorial ≤ 2 ^ (55 * N) := by
    calc (3 * M + 1).factorial ≤ (3 * M + 1) ^ (3 * M + 1) := Nat.factorial_le_pow _
      _ ≤ (2 ^ 55) ^ (3 * M + 1) := Nat.pow_le_pow_left w776203 _
      _ ≤ (2 ^ 55) ^ N := Nat.pow_le_pow_right (by positivity) hMN
      _ = 2 ^ (55 * N) := by rw [← pow_mul]
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 3 + 55 * N := ⟨_, rfl⟩
  have hc : w147340 M ≤ 2 ^ E := by
    unfold w147340
    rw [hE, pow_add]
    have w911673 : (6 : ℕ) ≤ 2 ^ 3 := by norm_num
    exact Nat.mul_le_mul w911673 hf
  have w400209 : E * 100 ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have w238992 : E * (300 * M) ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have t1 : w147340 M ^ 100 ≤ 2 ^ (E * G) := by
    calc w147340 M ^ 100 ≤ (2 ^ E) ^ 100 := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * 100) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) w400209
  have t2 : w147340 M ^ (300 * M) ≤ 2 ^ (E * G) := by
    calc w147340 M ^ (300 * M) ≤ (2 ^ E) ^ (300 * M) := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * (300 * M)) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) w238992
  have w823203 : (M + 1) ^ 2 ≤ 2 ^ 108 := by
    have w666177 : M + 1 ≤ 2 ^ 54 := by omega
    calc (M + 1) ^ 2 ≤ (2 ^ 54) ^ 2 := Nat.pow_le_pow_left w666177 2
      _ = 2 ^ 108 := by rw [← pow_mul]
  have w748634 : (1 : ℕ) ≤ 2 ^ (E * G) := Nat.one_le_two_pow
  have hB : w688126 M ≤ 2 ^ (E * G + 110) := by
    unfold w688126
    rw [pow_add]
    have w874698 : (M + 1) ^ 2 * w147340 M ^ (300 * M) ≤ 2 ^ 108 * 2 ^ (E * G) :=
      Nat.mul_le_mul w823203 t2
    generalize 2 ^ (E * G) = Y at t1 w748634 w874698 ⊢
    have w185005 : (2 : ℕ) ^ 108 = 324518553658426726783156020576256 := by norm_num
    have w260827 : (2 : ℕ) ^ 110 = 1298074214633706907132624082305024 := by norm_num
    rw [w185005] at w874698
    rw [w260827]
    omega
  have w750152 : 2 * D ≤ W := by omega
  have w354342 : 2 + (E * G + 110) * W ≤ T := by
    rw [hT, hE, hN, hG, hW]; norm_num
  calc 3 * w688126 M ^ (2 * D) ≤ 2 ^ 2 * (2 ^ (E * G + 110)) ^ W := by
        have h3 : (3 : ℕ) ≤ 2 ^ 2 := by norm_num
        refine Nat.mul_le_mul h3 ?_
        calc w688126 M ^ (2 * D) ≤ (2 ^ (E * G + 110)) ^ (2 * D) :=
              Nat.pow_le_pow_left hB _
          _ ≤ _ := Nat.pow_le_pow_right (by positivity) w750152
    _ = 2 ^ (2 + (E * G + 110) * W) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) w354342

end w387988.w415055
