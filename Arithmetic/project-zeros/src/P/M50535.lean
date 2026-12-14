module

public import P.M36977
public import P.M16817
public import P.M97925

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w279984

open w920300 w920300.v493898 w920300.v493898.w279984.w478601 w920300.v493898.w279984.w103167

theorem w716387 (P : w189047) {η : ℝ} (hη : 0 ≤ η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ w189047.wt P η m k₀ k₁ := by
  unfold w189047.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))

theorem w972429 (g : ℤ → ℕ) {β₀ η : ℝ} (hβ₀ : 0 < β₀) (w183792 : β₀ ≤ 1 / 100) (hη : 0 < η)
    (w018422 : η ≤ 1 / 100) (m : ℕ) : w189047.wt (w189047.w225257 g) η m 0 (w519940 β₀ η) ≤ m := by
  set T := w519940 β₀ η with w954161
  have w404670 : 0 ≤ T := by
    rw [w954161, w519940]; exact Int.ceil_nonneg (div_nonneg hβ₀.le hη.le)
  have w022006 : (T : ℝ) * η ≤ 2 / 100 := by
    have h1 : (T : ℝ) < β₀ / η + 1 := by rw [w954161, w519940]; exact Int.ceil_lt_add_one _
    have h2 : (T : ℝ) * η < (β₀ / η + 1) * η := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith
  have hS : Real.exp (T * η) - 1 ≤ 1 := by
    have := Real.exp_le_exp.mpr (w022006.trans (show (2 / 100 : ℝ) ≤ Real.log 2 by
      have := Real.log_two_gt_d9; linarith))
    rw [Real.exp_log (by norm_num)] at this
    linarith
  unfold w189047.wt
  calc ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 T,
        (w189047.w225257 g j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        have hl : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
        have hP : (w189047.w225257 g j k : ℝ) ≤ 1 := by
          unfold w189047.w225257; split_ifs <;> simp
        nlinarith [NNReal.coe_nonneg (w189047.w225257 g j k)]
    _ = m * (Real.exp (T * η) - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, w305351 η T w404670]
    _ ≤ m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

theorem w091452 {g : ℤ → ℕ} {β₀ η : ℝ} {m : ℕ} (hη : 0 < η) (hg : ∀ k, g k ≤ m) :
    η * ∑ k ∈ Finset.Ico 0 (w519940 β₀ η), (g k : ℝ) ≤ w189047.wt (w189047.w225257 g) η m 0 (w519940 β₀ η) := by
  unfold w189047.wt
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have w532320 : 0 ≤ k := (Finset.mem_Ico.mp hk).1
  have w725415 : ∑ j ∈ Finset.range m, (w189047.w225257 g j k : ℝ) = g k := by
    unfold w189047.w225257
    simp only [apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_one, NNReal.coe_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.range m).filter (fun j => j < g k) = Finset.range (g k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := hg k; omega
    rw [this, Finset.card_range]
  rw [← Finset.sum_mul, w725415, mul_comm]
  exact mul_le_mul_of_nonneg_left (w529849 hη.le w532320) (Nat.cast_nonneg _)


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w587758 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ} (w054873 : ∀ t, w699599 β₀ η n (f t))
    (hβ₀ : 0 < β₀) (w183792 : β₀ ≤ 1 / 100) (hη : 0 < η) (w282593 : η ≤ 1 / (2 : ℝ) ^ g) (hn : 1 ≤ n)
    (hnx : (n : ℝ) ≤ x) (τ : L ≃ₐ[ℚ] L) :
    (2 : ℝ) ^ g / (64 * n) * w031808 (Fintype.card (L ≃ₐ[ℚ] L)) n *
        (∑ β : Fin N × Fin n × Fin M, w189047.wt (w189047.w225257 fun k => f β.1 k - β.2.1) η n 0 (w519940 β₀ η)) -
      Fintype.card (L ≃ₐ[ℚ] L) * ((N * n * M : ℕ) : ℝ) * (v153280 n + 1) * (4 * n) ≤
      ∑ ν : Fin (w924283 N n M g) ⊕ Fin (w178955 N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
        w189047.wt (w189047.w225257 (w920300.w154273 L (w606557 (n := n) (M := M) f g) (w747806 (n := n) (M := M) f g η x) τ ν τ')) η n 0 (w519940 β₀ η) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : n ≤ ⌈x⌉₊ := by exact_mod_cast hnx.trans (Nat.le_ceil x)
  have hD : 0 < 2 ^ g := by positivity
  have w313153 : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact w282593
  have hr : v153280 n = 50 * n := rfl
  have w110546 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hfb : ∀ β : Fin N × Fin n × Fin M, ∀ k, f β.1 k - β.2.1 ≤ n := fun β k =>
    (Nat.sub_le _ _).trans ((w054873 β.1).1 k)
  obtain ⟨W, hW⟩ : ∃ W : Fin N × Fin n × Fin M → ℝ, ∀ β, W β =
      w189047.wt (w189047.w225257 fun k => f β.1 k - β.2.1) η n 0 (w519940 β₀ η) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin N × Fin n × Fin M → Fin (v153280 n + 1) → ℕ → ℝ, ∀ β i α, Q β i α =
      w189047.wt (w189047.w225257 (w538708 (slice (2 ^ g) (64 * n) (w599257 (n := n) f 1 η (v153280 n) 1 β i) α) 1 η ⌈x⌉₊))
        η n 0 (w519940 β₀ η) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin N × Fin n × Fin M → Fin (v153280 n + 1) × Fin (2 ^ g) → ℝ, ∀ β p, G β p =
      Q β p.1 p.2 + ((Fintype.card (L ≃ₐ[ℚ] L) - 1 : ℕ) : ℝ) * Q β (Fin.rev p.1) p.2 := ⟨_, fun _ _ => rfl⟩
  have w847363 : ∀ t : Fin (w924283 N n M g), ∑ τ' : L ≃ₐ[ℚ] L, w189047.wt (w189047.w225257
      (w920300.w154273 L (w606557 (n := n) (M := M) f g) (w747806 (n := n) (M := M) f g η x) τ (Sum.inl t) τ'))
        η n 0 (w519940 β₀ η) = W ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w568353 n g)).symm t).1 := by
    intro t
    classical
    simp only [w920300.w154273]
    rw [Fintype.sum_eq_single τ (fun τ' hτ' => by rw [if_neg hτ', w032996]), if_pos rfl, hW]
    rfl
  have hQb : ∀ (t : Fin (w178955 N n M g)) (b : Bool),
      w189047.wt (w189047.w225257 (w747806 (n := n) (M := M) f g η x t b)) η n 0 (w519940 β₀ η) =
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).1
          (if b then ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).2.1.1
            else Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).2.1.2 : ℕ) := by
    intro t b
    rw [hQ]
    rfl
  have hball : ∀ t : Fin (w178955 N n M g), ∑ τ' : L ≃ₐ[ℚ] L, w189047.wt (w189047.w225257
      (w920300.w154273 L (w606557 (n := n) (M := M) f g) (w747806 (n := n) (M := M) f g η x) τ (Sum.inr t) τ'))
        η n 0 (w519940 β₀ η) = G ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).1
          ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).2.1 := by
    intro t
    classical
    simp only [w920300.w154273, hQb]
    rw [Fintype.sum_eq_add_sum_compl τ, hG]
    have hc : ∀ τ' ∈ ({τ}ᶜ : Finset (L ≃ₐ[ℚ] L)),
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).1
          (if decide (τ' = τ) = true then ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).2.1.1
            else Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).2.1.2 : ℕ) =
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).1
          (Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).2.1.2 : ℕ) := by
      intro τ' hτ'
      have w713276 : τ' ≠ τ := by simpa using hτ'
      simp [w713276]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_compl, Finset.card_singleton, nsmul_eq_mul]
    simp
  have w526552 : ∀ y : (Fin N × Fin n × Fin M) × w568353 n g, G y.1 y.2.1 ≤ W y.1 := by
    intro y
    obtain ⟨β, ⟨⟨i, α⟩, hy⟩⟩ := y
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨hi, hα, hα'⟩ := hy'
    have hΘ : (0 : ℝ) < 64 * n := by linarith
    have hk := w289633 f w054873 w183792 one_pos hη hr β i hi hΘ hD (α : ℕ) hα hα'
    have w370123 := w517730 f w054873 w183792 one_pos hη hr β i hi hΘ hD (α : ℕ) hα
    have w146387 : Q β i α ≤ W β := by
      rw [hQ, hW, hk]
      exact w480029 (fun k => w185707 _ hη _ k) hη.le _ _ _
    have w376242 : Q β (Fin.rev i) α = 0 := by
      rw [hQ, w370123, show w538708 (0 : ℕ → ℝ → ℝ≥0) 1 η ⌈x⌉₊ = fun _ => 0 from funext (w194060 hη _),
        w032996]
    show G β (i, α) ≤ W β
    rw [hG]
    simp only
    rw [w376242, mul_zero, add_zero]
    exact w146387
  have hA : ∑ β : Fin N × Fin n × Fin M, ∑ p : Fin (v153280 n + 1) × Fin (2 ^ g), G β p ≤
      ∑ ν : Fin (w924283 N n M g) ⊕ Fin (w178955 N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
        w189047.wt (w189047.w225257 (w920300.w154273 L (w606557 (n := n) (M := M) f g) (w747806 (n := n) (M := M) f g η x) τ ν τ'))
          η n 0 (w519940 β₀ η) := by
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun t _ => w847363 t, Finset.sum_congr rfl fun t _ => hball t]
    have eK : ∑ t : Fin (w924283 N n M g), W ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w568353 n g)).symm t).1 =
        ∑ y : (Fin N × Fin n × Fin M) × w568353 n g, W y.1 :=
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × w568353 n g)).symm.sum_comp (fun y => W y.1)
    have eB : ∑ t : Fin (w178955 N n M g), G ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).1
        ((Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm t).2.1 =
        ∑ y : (Fin N × Fin n × Fin M) × w518888 n g, G y.1 y.2.1 :=
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × w518888 n g)).symm.sum_comp (fun y => G y.1 y.2.1)
    rw [eK, eB]
    have eL : ∑ β : Fin N × Fin n × Fin M, ∑ p : Fin (v153280 n + 1) × Fin (2 ^ g), G β p =
        ∑ y : (Fin N × Fin n × Fin M) × w568353 n g, G y.1 y.2.1 +
          ∑ y : (Fin N × Fin n × Fin M) × w518888 n g, G y.1 y.2.1 := by
      have w694113 : ∀ β, ∑ p : Fin (v153280 n + 1) × Fin (2 ^ g), G β p =
          ∑ p : w568353 n g, G β p.1 + ∑ p : w518888 n g, G β p.1 := fun β => by
        rw [← Finset.sum_subtype (w740294 n (v153280 n) (2 ^ g) (64 * n)) (fun _ => Iff.rfl) (G β),
          ← Finset.sum_subtype (w740294 n (v153280 n) (2 ^ g) (64 * n))ᶜ (fun _ => Finset.mem_compl) (G β),
          Finset.sum_add_sum_compl]
      rw [Finset.sum_congr rfl fun β _ => w694113 β, Finset.sum_add_distrib,
        ← Fintype.sum_prod_type' (f := fun β (p : w568353 n g) => G β p.1),
        ← Fintype.sum_prod_type' (f := fun β (p : w518888 n g) => G β p.1)]
    rw [eL]
    exact add_le_add (Finset.sum_le_sum fun y _ => w526552 y) le_rfl
  have hB : ∀ β, ∑ p : Fin (v153280 n + 1) × Fin (2 ^ g), G β p =
      Fintype.card (L ≃ₐ[ℚ] L) * ∑ i : Fin (v153280 n + 1), ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
    intro β
    have w501435 : ∑ p : Fin (v153280 n + 1) × Fin (2 ^ g), Q β (Fin.rev p.1) p.2 =
        ∑ p : Fin (v153280 n + 1) × Fin (2 ^ g), Q β p.1 p.2 :=
      (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin (2 ^ g)))).sum_comp
        (fun p : Fin (v153280 n + 1) × Fin (2 ^ g) => Q β p.1 p.2)
    have hsplit : ∑ p : Fin (v153280 n + 1) × Fin (2 ^ g), Q β p.1 p.2 =
        ∑ i : Fin (v153280 n + 1), ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun α => Q β i α) _
    simp only [hG]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, w501435, hsplit, Nat.cast_sub w110546]
    push_cast
    ring
  have hP : ∀ β i, ∑ α ∈ Finset.range (2 ^ g),
      w184041 (slice (2 ^ g) (64 * n) (w599257 (n := n) f 1 η (v153280 n) 1 β i) α) 1 β₀ ⌈x⌉₊ - 4 * n ≤
        ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
    intro β i
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have w721173 := w798117 f w054873 w183792 one_pos hη hr hn β i hD w313153 ⌈x⌉₊ hm
    have w618899 : ∀ α ∈ Finset.range (2 ^ g), w189047.wt (w189047.w225257 (w538708 (slice (2 ^ g) (64 * n)
        (w599257 (n := n) f 1 η (v153280 n) 1 β i) α) 1 η ⌈x⌉₊)) η ⌈x⌉₊ 0 (w519940 β₀ η) = Q β i α := by
      intro α _
      have hw := (w488640 f w054873 w183792 one_pos hη hr hn β i hD w313153 2 ⌈x⌉₊ hm).2 α
      rw [hQ, w915230 _ _ (fun k => (hw.1 k).trans hm), w915230 _ _ hw.1]
    rw [Finset.sum_congr rfl w618899] at w721173
    linarith
  have w141544 : ∀ β : Fin N × Fin n × Fin M, ∀ j k', w189047.w225257 (fun k => f β.1 k - β.2.1) j k' ≠ 0 →
      0 ≤ k' ∧ (k' + 1) * η ≤ β₀ := by
    intro β j k' h0
    unfold w189047.w225257 at h0
    by_cases hj : j < f β.1 k' - β.2.1
    · exact (w054873 β.1).2 k' (by omega)
    · rw [if_neg hj] at h0
      exact absurd rfl h0
  obtain ⟨I, hI⟩ : ∃ I : Fin N × Fin n × Fin M → ℕ → ℝ, ∀ β j, I β j =
      ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (w826752 f 1 η β j μ : ℝ) / 1 := ⟨_, fun _ _ => rfl⟩
  have hS : ∀ β, ∑ j ∈ Finset.range ⌈x⌉₊, I β j = W β := by
    intro β
    simp only [hI]
    rw [hW, w915230 _ _ (hfb β), ← w915230 _ _ (fun k => (hfb β k).trans hm)]
    exact w045057 _ one_pos hη hβ₀ ⌈x⌉₊ (w141544 β)
  have w343979 : ∀ β, ∑ i : Fin (v153280 n + 1), ∑ α ∈ Finset.range (2 ^ g), w184041 (slice (2 ^ g) (64 * n) (w599257 (n := n) f 1 η (v153280 n) 1 β i) α) 1 β₀ ⌈x⌉₊ =
      ((2 ^ g : ℕ) : ℝ) / (64 * n) * ((∑ i : Fin (v153280 n + 1), ((v153280 n - i : ℕ) : ℝ)) * W β +
        (v153280 n + 1) * ∑ k' : Fin n, W (β.1, k', β.2.2)) := by
    intro β
    unfold w184041
    rw [w467079, Finset.sum_congr rfl fun j _ => w548560 f w054873 hn w183792 hη (2 ^ g) β j]
    simp only [← hI]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.range ⌈x⌉₊) (t := Finset.univ), hS]
    simp only [hS]
  have hW' : ∑ β : Fin N × Fin n × Fin M, ∑ k' : Fin n, W (β.1, k', β.2.2) = n * ∑ β, W β := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
  have hC : ∑ β : Fin N × Fin n × Fin M, ∑ i : Fin (v153280 n + 1), ∑ α ∈ Finset.range (2 ^ g), w184041 (slice (2 ^ g) (64 * n) (w599257 (n := n) f 1 η (v153280 n) 1 β i) α) 1 β₀ ⌈x⌉₊ =
      ((2 ^ g : ℕ) : ℝ) / (64 * n) * ((∑ i : Fin (v153280 n + 1), ((v153280 n - i : ℕ) : ℝ)) + (v153280 n + 1) * n) *
        ∑ β, W β := by
    rw [Finset.sum_congr rfl fun β _ => w343979 β, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hW']
    ring
  have w666939 : (∑ i : Fin (v153280 n + 1), ((v153280 n - i : ℕ) : ℝ)) = ((v153280 n * (v153280 n + 1) / 2 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => v153280 n - i) (v153280 n + 1)]
    have := Finset.sum_range_reflect (fun i => i) (v153280 n + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  have h1 : ∀ β : Fin N × Fin n × Fin M, (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
      (∑ i : Fin (v153280 n + 1), ∑ α ∈ Finset.range (2 ^ g), w184041 (slice (2 ^ g) (64 * n) (w599257 (n := n) f 1 η (v153280 n) 1 β i) α) 1 β₀ ⌈x⌉₊) -
        Fintype.card (L ≃ₐ[ℚ] L) * ((v153280 n + 1) * (4 * n)) ≤ ∑ p : Fin (v153280 n + 1) × Fin (2 ^ g), G β p := by
    intro β
    rw [hB β]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (v153280 n + 1)))) => hP β i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have w579870 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 w579870
    push_cast at h3 ⊢
    linarith
  have w310528 : (∑ β : Fin N × Fin n × Fin M, w189047.wt (w189047.w225257 fun k => f β.1 k - β.2.1) η n 0 (w519940 β₀ η)) =
      ∑ β, W β := Finset.sum_congr rfl fun β _ => (hW β).symm
  rw [w310528]
  refine le_trans (le_of_eq ?_) (le_trans (Finset.sum_le_sum fun β _ => h1 β) hA)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hC, w666939, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  unfold w031808
  push_cast
  ring

end w920300.v493898.w279984
