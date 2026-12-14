module
public import P.M81078
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

def w908040 {M : ℕ} (σ : w935068 g 2 → w935068 g M) : Prop :=
  ∀ s j, ((σ s).1 j : ℕ) % 2 = s.1 j ∧ ((σ s).2 j : ℕ) % 2 = s.2 j

def w890875 (M : ℕ) (σ : w935068 g 2 → w935068 g M) : w666587 g M :=
  ∏ s, ⟨w252331 M (σ s), w343485 M (σ s)⟩

private theorem w616390 {M : ℕ} (σ : w935068 g 2 → w935068 g M) :
    w908040 σ ↔ ∀ s, w872294 (σ s) = s := by
  simp [w908040, w872294, Prod.ext_iff, funext_iff, Fin.ext_iff, forall_and]

theorem w398124.w908841 {M : ℕ} (h2 : 2 ∣ M) (Γ : w398124 g M) :
    ∃ e : Equiv.Perm (w935068 g 2), ∀ σ : w935068 g 2 → w935068 g M,
      (w908040 σ ↔ w908040 (Γ.perm ∘ σ ∘ e)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, fun σ => ⟨fun _ s j => ((σ s).1 j).elim0, fun _ s j => ((σ s).1 j).elim0⟩⟩
  have w889174 : 2 ≤ M := Nat.le_of_dvd hM h2
  set p : w935068 g 2 → w935068 g 2 := fun t => w872294 (Γ.perm (w172174 w889174 t)) with hp
  have hcomm : ∀ a, w872294 (Γ.perm a) = p (w872294 a) := fun a => by
    have h : w319653 a (w172174 w889174 (w872294 a)) :=
      (w847204 _ _).2 (w928599 w889174 _).symm
    exact (w847204 _ _).1 (Γ.w610866 _ _ h)
  have hsurj : Function.Surjective p := fun t => ⟨w872294 (Γ.perm.symm (w172174 w889174 t)), by
    rw [← hcomm, Equiv.apply_symm_apply, w928599]⟩
  have hinj : Function.Injective p := Finite.injective_iff_surjective.2 hsurj
  refine ⟨(Equiv.ofBijective p ⟨hinj, hsurj⟩).symm, fun σ => ?_⟩
  have hpe : ∀ s, p ((Equiv.ofBijective p ⟨hinj, hsurj⟩).symm s) = s :=
    (Equiv.ofBijective p ⟨hinj, hsurj⟩).apply_symm_apply
  simp only [w616390, Function.comp_apply, hcomm]
  constructor
  · intro h s
    rw [h, hpe]
  · intro h s
    obtain ⟨t, rfl⟩ := (Equiv.ofBijective p ⟨hinj, hsurj⟩).symm.surjective s
    exact hinj ((h t).trans (hpe t).symm)
theorem w548251 (g : ℕ) {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {c : ℝ}
    (hc : 0 < c) : ∃ C c' : ℝ, 0 < c' ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ →
      ∀ σ : w935068 g 2 → w935068 g M, w908040 σ →
        ‖w941579 M τ σ‖ ≤ C * Real.exp (-c' * w090844 τ) := by
  obtain ⟨C₀, hC₀⟩ := w177980 g hc
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set K := max C₀ 1
  set B : w935068 g M → ℝ := fun x => ∑' n : Fin g → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + ((x.1 j : ℕ) : ℝ) / M) ^ 2) with hB
  have hB0 : ∀ x, 0 ≤ B x := fun x => tsum_nonneg fun n => (Real.exp_pos _).le
  refine ⟨(∑ x, B x) * K ^ Fintype.card (w935068 g 2), Real.pi * c * (1 / M) ^ 2 / 2, by positivity,
    fun τ hτ σ hσ => ?_⟩
  set s₀ : w935068 g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖w667951 M τ (σ s₀)‖ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * w090844 τ) * ∑ x, B x := by
    have hθ : w667951 M τ (σ s₀) = w909634 0 τ (fun j => (((σ s₀).1 j : ℕ) : ℝ) / M)
        fun j => ((((((σ s₀).2 j : ℕ) : ℝ) / M : ℝ)) : ℂ) := by
      rw [w667951, w639509, w970752]
      congr 1
      funext j
      simp
    rw [hθ]
    refine (w575510 hc (by positivity) hτ _ _ fun j n =>
      w062507 hM h2 (hσ s₀ j).1 n).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun x _ => hB0 x) (Finset.mem_univ (σ s₀)))
      (Real.exp_pos _).le
  have h₁ : ∀ s, ‖w667951 M τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (w667951 M τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have w220781 : ∏ s ∈ Finset.univ.erase s₀, ‖w667951 M τ (σ s)‖ ≤
      K ^ Fintype.card (w935068 g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (w935068 g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [w941579, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * w090844 τ) * (∑ x, B x) *
        K ^ Fintype.card (w935068 g 2) :=
        mul_le_mul h₀ w220781 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

def w688208 (g M : ℕ) : Prop :=
  (∀ σ : w935068 g 2 → w935068 g M, w908040 σ →
    w890875 M σ ∈ (Ideal.span (Set.range fun f : Frame g M =>
      (⟨w725268 M f, w616626 M f⟩ : w666587 g M))).radical ∧
    w890875 M σ ∈ (Ideal.span (Set.range fun E : Fin g → w935068 g M =>
      (⟨w829896 M E, w740119 M E⟩ : w666587 g M))).radical) ∧
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∃ σ : w935068 g 2 → w935068 g M, w908040 σ ∧ w941579 M τ σ ≠ 0

private theorem w658936 (M : ℕ) (σ : w935068 g 2 → w935068 g M)
    (x : w144373 g) :
    (w890875 M σ).1.1 x = x.1 none ^ 4 ^ g * w941579 M (w144437 x.1) σ := by
  have h : (w890875 M σ).1 = ∏ s, w252331 M (σ s) := by
    simp [w890875]
  change w999892.v080867 x (w890875 M σ).1 = _
  rw [h, map_prod]
  change ∏ s, (w252331 M (σ s)).1 x = _
  simp only [w025360, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    w870290, w941579]

private theorem w417682 {M : ℕ} (hB : w906356 g M) {ι : Type}
    [Fintype ι] {N : ℕ} (hN : 0 < N) (G : ι → w034115 g) (hG : ∀ i, G i ∈ w666587 g M)
    (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hGf : ∀ i (x : w144373 g), (G i).1 x = x.1 none ^ (N * 4 ^ g) * f (w144437 x.1) i)
    (σ : w935068 g 2 → w935068 g M) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ‖w941579 M τ σ‖ ^ N ≤ C * ‖f τ‖) :
    w890875 M σ ∈ (Ideal.span (Set.range fun i => (⟨G i, hG i⟩ : w666587 g M))).radical := by
  have hχ : ∀ x : w144373 g, ((w890875 M σ).1 ^ N).1 x =
      x.1 none ^ (N * 4 ^ g * 1) * w941579 M (w144437 x.1) σ ^ N := fun x => by
    change w999892.v080867 x ((w890875 M σ).1 ^ N) = _
    rw [map_pow]
    change ((w890875 M σ).1.1 x) ^ N = _
    rw [w658936, mul_pow, ← pow_mul, mul_one, mul_comm (4 ^ g) N]
  have hbound : ∀ x : w144373 g, ‖((w890875 M σ).1 ^ N).1 x‖ ≤
      C * ‖fun i => (G i).1 x‖ ^ 1 := fun x => by
    have w573381 : (fun i => (G i).1 x) = x.1 none ^ (N * 4 ^ g) • f (w144437 x.1) :=
      funext fun i => by rw [hGf, Pi.smul_apply, smul_eq_mul]
    rw [hχ, w573381, pow_one]
    simp only [norm_smul, norm_mul, norm_pow, mul_one]
    calc ‖x.1 none‖ ^ (N * 4 ^ g) * ‖w941579 M (w144437 x.1) σ‖ ^ N
        ≤ ‖x.1 none‖ ^ (N * 4 ^ g) * (C * ‖f (w144437 x.1)‖) :=
          mul_le_mul_of_nonneg_left (hC _ x.2) (by positivity)
      _ = C * (‖x.1 none‖ ^ (N * 4 ^ g) * ‖f (w144437 x.1)‖) := by ring
  obtain ⟨m, Q, hQ, heq⟩ := hB ι (N * 4 ^ g) 1 G ((w890875 M σ).1 ^ N)
    (fun i => ⟨hG i, fun τ => f τ i, hGf i⟩) (by positivity)
    ((w666587 g M).pow_mem (w890875 M σ).2 N)
    ⟨fun τ => w941579 M τ σ ^ N, hχ⟩ ⟨C, hbound⟩
  set G' : ι → w666587 g M := fun i => ⟨G i, hG i⟩ with hG'
  have w107972 : ∀ R : MvPolynomial ι ℚ, (w666587 g M).val (MvPolynomial.aeval G' R) =
      MvPolynomial.aeval G R := fun R =>
    AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℚ) (f := G') (w666587 g M).val) R
  have heq' : (w890875 M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval G' (Q (m - j)) * (w890875 M σ ^ N) ^ j = 0 := by
    have hc : ∀ R : MvPolynomial ι ℚ, ((MvPolynomial.aeval G' R : w666587 g M) : w034115 g) =
        MvPolynomial.aeval G R := w107972
    have key : (((w890875 M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
        MvPolynomial.aeval G' (Q (m - j)) * (w890875 M σ ^ N) ^ j : w666587 g M) : w034115 g) =
          ((0 : w666587 g M) : w034115 g) := by
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_zero,
        AddSubmonoidClass.coe_finsetSum, hc]
      exact heq
    exact Subtype.val_injective key
  have hmem : ∀ j ∈ Finset.range m, MvPolynomial.aeval G' (Q (m - j)) * (w890875 M σ ^ N) ^ j ∈
      Ideal.span (Set.range G') := fun j hj =>
    Ideal.mul_mem_right _ _ (w622957 G' (hQ (m - j))
      (by have := Finset.mem_range.1 hj; rw [mul_one]; omega))
  refine ⟨N * m, ?_⟩
  rw [pow_mul, eq_neg_of_add_eq_zero_left heq']
  exact neg_mem (Ideal.sum_mem _ hmem)

private theorem w276232 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (hB : w906356 g M)
    {c : ℝ} (hc : 0 < c) (w418967 : w669896 g M c) {ι : Type} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : 0 < k)
    (F : ι → w034115 g) (hF : ∀ i, F i ∈ w666587 g M) (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hFf : ∀ i (x : w144373 g), (F i).1 x = x.1 none ^ k * f (w144437 x.1) i)
    (hf : ∀ (Γ : w398124 g M) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ → ∀ i', ∃ i,
      ‖f τ i‖ = ‖Γ.factor τ‖ ^ k * ‖f (Γ.act τ) i'‖)
    {C₃ K : ℝ} (w512983 : 0 < C₃)
    (w800715 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ → C₃ * Real.exp (-K * w090844 τ / M ^ 2) ≤ ‖f τ‖)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ → 1 / 2 ≤ ‖w667951 M τ‖)
    {σ : w935068 g 2 → w935068 g M} (hσ : w908040 σ) :
    w890875 M σ ∈ (Ideal.span (Set.range fun i => (⟨F i, hF i⟩ : w666587 g M))).radical := by
  have : Nonempty (w935068 g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  obtain ⟨C₁, c', hc', hχ₁⟩ := w548251 g hM h2 hc
  obtain ⟨D, hD0, hχ⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ → ∀ σ : w935068 g 2 → w935068 g M,
      w908040 σ → ‖w941579 M τ σ‖ ≤ D * Real.exp (-c' * w090844 τ) :=
    ⟨max C₁ 0, le_max_right _ _, fun τ hτ σ hσ =>
      (hχ₁ τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  obtain ⟨N, w844260, w291209⟩ : ∃ N : ℕ, k ≤ N * 4 ^ g ∧ K / M ^ 2 ≤ N * c' := by
    refine ⟨k + ⌈K / M ^ 2 / c'⌉₊, (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)), ?_⟩
    have h1 := Nat.le_ceil (K / M ^ 2 / c')
    rw [div_le_iff₀ hc'] at h1
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hc'.le]
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at w844260
      omega
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, k + r = N * 4 ^ g := ⟨N * 4 ^ g - k, by omega⟩
  let G : ι × w935068 g M → w034115 g := fun p => F p.1 * w252331 M p.2 ^ r
  have hG : ∀ p, G p ∈ w666587 g M := fun p =>
    (w666587 g M).mul_mem (hF p.1) ((w666587 g M).pow_mem (w343485 M p.2) r)
  let w341874 : Matrix (Fin g) (Fin g) ℂ → ι × w935068 g M → ℂ := fun τ p =>
    f τ p.1 * w667951 M τ p.2 ^ r
  have hGf : ∀ p (x : w144373 g), (G p).1 x = x.1 none ^ (N * 4 ^ g) * w341874 (w144437 x.1) p := by
    intro p x
    change w999892.v080867 x (F p.1 * w252331 M p.2 ^ r) = _
    rw [map_mul, map_pow]
    change (F p.1).1 x * ((w252331 M p.2).1 x) ^ r = _
    rw [hFf, w025360, ← hr]
    ring
  have hbound : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ‖w941579 M τ σ‖ ^ N ≤ D ^ N / C₃ * 2 ^ r * ‖w341874 τ‖ := by
    intro τ hτ
    obtain ⟨Γ, hΓ⟩ := w418967 τ hτ
    obtain ⟨e, he⟩ := Γ.w908841 h2
    have hμ : 0 < ‖Γ.factor τ‖ := norm_pos_iff.2 (Γ.w340695 τ hτ)
    have w918553 : ∀ a, ‖w667951 M τ a‖ = ‖Γ.factor τ‖ * ‖w667951 M (Γ.act τ) (Γ.perm a)‖ := fun a => by
      rw [Γ.w334906 τ hτ a, norm_mul, norm_mul, norm_pow, w187292, one_pow, one_mul]
    have w773950 := w986727 Γ.perm e.symm w918553 σ
    rw [Equiv.symm_symm] at w773950
    have hσ' : w908040 fun s => Γ.perm (σ (e s)) := (he σ).1 hσ
    have ht : 0 ≤ w090844 (Γ.act τ) := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
    have h1 : ‖w941579 M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N ≤
        D ^ N * Real.exp (-K * w090844 (Γ.act τ) / M ^ 2) := by
      calc _ ≤ (D * Real.exp (-c' * w090844 (Γ.act τ))) ^ N :=
            pow_le_pow_left₀ (norm_nonneg _) (hχ _ hΓ _ hσ') N
        _ = D ^ N * Real.exp (-c' * w090844 (Γ.act τ)) ^ N := mul_pow _ _ _
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD0 _)
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have : -K * w090844 (Γ.act τ) / M ^ 2 = -(K / M ^ 2) * w090844 (Γ.act τ) := by ring
          rw [this]
          linarith [mul_le_mul_of_nonneg_right w291209 ht]
    have h2' : C₃ * Real.exp (-K * w090844 (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ := w800715 _ hΓ
    have h3 : 1 ≤ (2 * ‖w667951 M (Γ.act τ)‖) ^ r := one_le_pow₀ (by linarith [hθ _ hΓ])
    obtain ⟨i', hi'⟩ := w038840 (f (Γ.act τ))
    obtain ⟨a', ha'⟩ := w038840 (w667951 M (Γ.act τ))
    obtain ⟨i, hi⟩ := hf Γ τ hτ i'
    have hg : ‖w341874 τ (i, Γ.perm.symm a')‖ ≤ ‖w341874 τ‖ := norm_le_pi_norm _ _
    have w566702 : ‖w341874 τ (i, Γ.perm.symm a')‖ = ‖Γ.factor τ‖ ^ (N * 4 ^ g) *
        (‖f (Γ.act τ) i'‖ * ‖w667951 M (Γ.act τ) a'‖ ^ r) := by
      change ‖f τ i * w667951 M τ (Γ.perm.symm a') ^ r‖ = _
      rw [norm_mul, norm_pow, hi, w918553, Equiv.apply_symm_apply, ← hr]
      ring
    have hE : Real.exp (-K * w090844 (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ / C₃ := by
      rw [le_div_iff₀ w512983]
      linarith
    rw [w773950, mul_pow, ← pow_mul]
    calc ‖Γ.factor τ‖ ^ (4 ^ g * N) * ‖w941579 M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N
        ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * Real.exp (-K * w090844 (Γ.act τ) / M ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (pow_nonneg hD0 _)) (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) *
            (2 * ‖w667951 M (Γ.act τ)‖) ^ r :=
          le_mul_of_one_le_right (mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg hD0 _) (div_nonneg (norm_nonneg _) w512983.le))) h3
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ) i'‖ / C₃)) *
            (2 * ‖w667951 M (Γ.act τ) a'‖) ^ r := by
          gcongr
      _ = D ^ N / C₃ * 2 ^ r * (‖Γ.factor τ‖ ^ (N * 4 ^ g) *
            (‖f (Γ.act τ) i'‖ * ‖w667951 M (Γ.act τ) a'‖ ^ r)) := by
          rw [mul_comm (4 ^ g) N]
          ring
      _ ≤ D ^ N / C₃ * 2 ^ r * ‖w341874 τ‖ := by
          rw [← w566702]
          exact mul_le_mul_of_nonneg_left hg
            (mul_nonneg (div_nonneg (pow_nonneg hD0 _) w512983.le) (by positivity))
  refine Ideal.radical_mono ?_ (w417682 hB hN G hG w341874 hGf σ hbound)
  rw [Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  have hp : (⟨G p, hG p⟩ : w666587 g M) =
      ⟨F p.1, hF p.1⟩ * ⟨w252331 M p.2, w343485 M p.2⟩ ^ r :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow])
  exact Set.mem_of_eq_of_mem hp (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p.1, rfl⟩))

theorem w490353 {g M : ℕ} {c : ℝ} (hL : w045875 g c M)
    (hF : ∀ g' ≤ g, w096935 g' M) : w688208 g M := by
  have hc := hL.w219980
  have hM := hL.v585129
  have h4 := hL.w047387
  have hA := hL.w054646
  have w735810 : w669896 g M c := hL.w592122 le_rfl
  obtain ⟨K₁, -, hW⟩ := w682951 g hc
  obtain ⟨K₂, -, hD⟩ := w665172 g hc
  obtain ⟨K₃, -, hP⟩ := w829815 g hc
  have w624850 : w168131 g c (1 / 2) M :=
    (hA g le_rfl).1.mono (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast w899859 g))
  have h2 : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have w889174 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hB := (hF g le_rfl).2.2.2.1
  have : Nonempty (w935068 g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ → 1 / 2 ≤ ‖w667951 M τ‖ := fun τ hτ => by
    obtain ⟨l, w239942, hl⟩ := w490293 (g := g) hM 0
    have h := w624850 τ hτ 0 (fun j => by simp) 0 (by simp)
    rw [hl 0 τ hτ.1 0] at h
    have ht : w745677 τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by simp [w745677]
    have hw : w223043 (0 : Multiset (Fin g)) (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
      simp [w223043]
    rw [ht, hw, norm_one] at h
    simp only [mul_one] at h
    have w378092 : ∀ a, w970752 0 M τ 0 a = w667951 M τ a := fun a => by
      rw [w667951, w639509]
    simp only [w378092] at h
    have hS : ‖∑ a, l a * w667951 M τ a‖ ≤ ‖w667951 M τ‖ :=
      calc ‖∑ a, l a * w667951 M τ a‖ ≤ ∑ a, ‖l a * w667951 M τ a‖ := norm_sum_le _ _
        _ ≤ ∑ a, ‖l a‖ * ‖w667951 M τ‖ := Finset.sum_le_sum fun a _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
        _ = (∑ a, ‖l a‖) * ‖w667951 M τ‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ‖w667951 M τ‖ := mul_le_mul_of_nonneg_right w239942 (norm_nonneg _)
        _ = ‖w667951 M τ‖ := one_mul _
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hsq : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h1 := norm_sub_norm_le (1 : ℂ) (∑ a, l a * w667951 M τ a)
    rw [norm_sub_rev, norm_one] at h1
    linarith
  obtain ⟨C₃, w512983, w785563⟩ := hW M hM hA
  obtain ⟨C₄, w538917, w229152⟩ := hD M hM hA
  refine ⟨fun σ hσ => ⟨?_, ?_⟩, fun τ hτ => ?_⟩
  · exact w276232 hM h2 hB hc (w735810) (k := w277345 g)
      (by unfold w277345; positivity) (w725268 M) (w616626 M) (w593078 M)
      (w629404 M) (fun Γ τ hτ f' => ⟨Γ.perm.symm ∘ f', by
        rw [Γ.w282201 hτ, norm_mul, norm_mul, norm_pow, norm_pow, w187292, one_pow, one_mul,
          show Γ.perm ∘ (Γ.perm.symm ∘ f') = f' from funext fun x => Γ.perm.apply_symm_apply (f' x)]⟩)
      w512983 w785563 hθ hσ
  · exact w276232 hM h2 hB hc (w735810) (k := g + 2) (by omega) (w829896 M)
      (w740119 M) (w652013 M) (w556697 M) (fun Γ τ hτ E => ⟨Γ.perm.symm ∘ E, by
        rw [Γ.w944563 τ hτ, norm_mul, norm_mul, norm_pow, norm_pow, w187292, one_pow,
          one_mul, show Γ.perm ∘ (Γ.perm.symm ∘ E) = E from funext fun x => Γ.perm.apply_symm_apply (E x)]⟩)
      w538917 w229152 hθ hσ
  · obtain ⟨Γ, hΓ⟩ := w735810 τ hτ
    obtain ⟨e, he⟩ := Γ.w908841 h2
    obtain ⟨C₅, w400955, w460004⟩ := hP M hM hL.w224217 h2
    choose σ' w435702 w551458 using fun t : w935068 g 2 => w460004 (Γ.act τ) hΓ (w172174 w889174 t)
    have hσ' : w908040 σ' := (w616390 σ').2 fun t =>
      ((w847204 _ _).1 (w435702 t)).trans (w928599 w889174 t)
    refine ⟨fun s => Γ.perm.symm (σ' (e.symm s)), (he _).2 ?_, ?_⟩
    · have hcomp : (Γ.perm ∘ (fun s => Γ.perm.symm (σ' (e.symm s))) ∘ e) = σ' := funext fun s => by simp
      rw [hcomp]
      exact hσ'
    · rw [w941579, Finset.prod_ne_zero_iff]
      intro s _
      rw [Γ.w334906 τ hτ, Equiv.apply_symm_apply]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ fun h0 => ?_) (Γ.w340695 τ hτ)) fun h0 => ?_
      · have h1 := w187292 M
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      · have h1 := w551458 (e.symm s)
        rw [h0, norm_zero] at h1
        exact absurd h1 (not_le.2 (mul_pos w400955 (Real.exp_pos _)))

theorem w402498 (hr : w005582) (hf : w577392) (g : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → w688208 g M := by
  obtain ⟨c, M₀, hL⟩ := w254651 hr g
  choose M₁ hM₁ using hf
  refine ⟨M₀ + ∑ g' ∈ Finset.range (g + 1), M₁ g', fun M hM w432643 h4 => ?_⟩
  refine w490353 (hL M (by omega) hM h4) fun g' hg' => ?_
  have hle : M₁ g' ≤ ∑ g' ∈ Finset.range (g + 1), M₁ g' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))
  exact hM₁ g' M hM (by omega) h4

end w439130.w611278
