module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M66979
public import P.M10060
public import P.M43701
public import P.M73955
public import P.M51900
public import P.M97304
public import P.M00916

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w080899 (hH : w416668) : ∃ (w269188 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (w007812 : ℕ) (D R o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → w211475 η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ w007812 →
    (w007812 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : w908784 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      v542217 (w748150 r S.st.y q' (Real.toNNReal (2 / 5 * h)) w007812) (w007812 / (2 / 5 * h) + 2)
              ((10 * r : ℝ)⁻¹ * (10 * (r + 1).choose 2 * D + C * (2 / 5 * h) * r ^ 3 * (w117493 S.st.y + 1) ^ 2) +
                sc.T ^ c)
              (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        w790130 (w748150 r S.st.y q' (Real.toNNReal (2 / 5 * h)) w007812) (w007812 / (2 / 5 * h) + 2) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        w117493 (w748150 r S.st.y q' (Real.toNNReal (2 / 5 * h)) w007812) ≤ C * Real.sqrt r * (w117493 S.st.y + 1) ∧
        v974137 (w748150 r S.st.y q' (Real.toNNReal (2 / 5 * h)) w007812) (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T) := by
  obtain ⟨C₀, hC₀, w539097⟩ := w185480.w820102
  refine ⟨0, 1000 * C₀, by linarith, fun ce _ => ⟨10000 * (⌈1000 * C₀⌉₊ + 1), ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ w007812 D R o ε U δ w978939 w878374 hr1 hrm hmn w531083 hq hlq w569335 w424376
    hD0 hD1 hR1 w713276 w116903 w122121 hδ hU S
  have w645331 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast Fintype.card_pos
  have hrM : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have w679150 : sc.T ^ 10 ≤ (q : ℝ) := by
    refine le_trans ?_ hq
    have h1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
    have h2 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc sc.T ^ 10 = 1 * 1 * 1 * sc.T ^ 10 := by ring
      _ ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by gcongr
  have w831488 : 1 ≤ Real.log q := by
    have w857782 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.w487912]) (by norm_num)
    have hq3 : Real.exp 1 ≤ (q : ℝ) := by linarith [Real.exp_one_lt_d9, sc.w487912]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) hq3
  have w221587 : 0 ≤ w117493 S.st.y := by
    unfold w117493; split_ifs
    exacts [dist_nonneg, le_rfl]
  have w563615 := w855313.w626253 (by linarith) w116903 S.st.rat
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h1 : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) :=
      Nat.choose_le_pow_div 2 (r + 1)
    have h2 : ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_self (by positivity) (by norm_num [Nat.factorial])
    push_cast at h1 h2
    linarith
  have N := w800853.w483221 C₀ sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o w007812
    (w117493 S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) hC₀ sc.w487912 w878374.ge w878374.pow_le w978939.w712866 w978939.w659948 w878374.hT
    (by exact_mod_cast hr1) hrM w878374.names w831488 hlq w569335 w424376 hD0 hD1 hR1 w116903 w122121 w221587 w563615 (by positivity) hch
  dsimp only at N
  obtain ⟨⟨w767044, w088852, w102513, hTS, w795835, hδ1, hδ2, hwit⟩, ⟨w447218, w669210⟩, ⟨w645603, hσ1, w940100, w242735, heR, w378356⟩,
      ⟨w783453, w261063, w671969, w331640, hc1, w009678, hc3⟩, ⟨hs1, w344415, w874173⟩, ⟨hfR, w162464, hfo⟩, ⟨w044520, w351207, w107818, w049095⟩⟩ := N
  have w080981 : w142918 ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨w088852, w102513, hTS, w795835, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := w977064.w732206 w080981 hr1 (y := S.st.y) (by linarith) hD0 w116903 w447218 w669210 S.st.rat
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with w026115
  have hϖ : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by linarith)
  have w837062 : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact w242735
  have w023342 : ∀ v : Option ℤ, v542217 (w920300.v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (w255945 r S.st.y))
      (((r : ℝ) + 1) ^ 2 * (R + sc.T⁻¹) + 20 * ((r : ℝ) + 1) *
          (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) *
          (1 + Real.log ((Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) / sc.T⁻¹)) + r + 2)
      ((((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
      (((r : ℝ) + 1) ^ 2 * (o + sc.T⁻¹) + (2 * (r : ℝ) + r + 3) * sc.T⁻¹) := by
    intro v
    have := w920300.v173046.w080899 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') w080981 v 0 (by rw [NNReal.coe_zero, add_zero]; exact w645603) hσ1 w940100 w837062
      (by rw [NNReal.coe_zero, add_zero]; exact heR) w378356 hrows
    simpa only [NNReal.coe_zero, add_zero] using this
  have hsum : ∀ E : ℝ, ∑ i, ((w920300.Filter.w364621 (w920300.Filter.w071925 i) : ℝ≥0) : ℝ) * E = 10 * E := by
    intro E
    simp [Fin.sum_univ_three, w920300.Filter.w071925, w920300.Filter.w364621] <;> ring
  obtain ⟨w060970, w426048⟩ := w539097 w w080981 ϖ (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hϖ]; exact w783453) w007812
    (fun v => w920300.v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (w255945 r S.st.y))
    (fun _ => (((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
    (ν := Real.sqrt ((r : ℝ) ^ 3) * w117493 S.st.y) w261063 w671969 (by positivity) (fun _ => w331640)
    (fun i => w023342 _)
    (fun i => (w920300.v173046.w251047 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') _ _ _).trans (w977064.w116971 r _))
    (by rw [hϖ]; exact hc1) (by rw [hϖ]; exact w009678) (by rw [hsum, hϖ]; exact hc3)
  rw [hsum, hϖ] at w060970
  have hcs : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  have w387345 := w949402 w080981 (10 * r : ℝ≥0)⁻¹ (by rw [hcs]; exact hs1) w344415 w874173 w060970
  rw [hcs] at w387345
  have hfin := w975957 w387345 hfR w162464 hfo
  refine ⟨hfin, fun X hX => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hd⟩ := hfin X hX
    exact ⟨u, hu.range, hd⟩
  · show w117493 (w889322.smul (10 * r : ℝ≥0)⁻¹ (w920300.Filter.w966174 ϖ w007812 _)) ≤ _
    rw [w770330.w278043, hcs]
    refine le_trans ?_ w044520
    gcongr
  · have hS' : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact w351207
    have hw : ∀ i : Fin 3, v974137 (w889322.smul (w920300.Filter.w364621 (w920300.Filter.w071925 i))
        (w920300.v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => q') (w920300.Filter.w071925 i) 0 (w255945 r S.st.y)))
        (sc.T ^ (1 / 1000 : ℝ)) (8 * r) 0 := by
      intro i
      refine w132258 (w171939 _ (w920300.v173046.w201624 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') (w920300.Filter.w071925 i) 0 _ hS')) ?_ (by simp)
      have w351557 : ((w920300.Filter.w364621 (w920300.Filter.w071925 i) : ℝ≥0) : ℝ) ≤ 4 := by
        fin_cases i <;> simp [w920300.Filter.w071925, w920300.Filter.w364621] <;> norm_num
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have w376869 := mul_le_mul_of_nonneg_right w351557 (by positivity : (0 : ℝ) ≤ 2 * r)
      rw [NNReal.coe_zero, add_zero]
      linarith
    have w167635 : w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
    have w845218 : 0 < ϖ := by rw [← NNReal.coe_pos, hϖ]; linarith
    have hm := w171939 (10 * r : ℝ≥0)⁻¹
      (w171939 3 (w361056 w920300.Filter.w999859 w167635 (by norm_num) w845218 w007812 hw))
    refine w132258 hm ?_ ?_
    · rw [hcs]; push_cast; linarith [w107818]
    · rw [hcs, hϖ]; push_cast; linarith [w049095]

end w920300.v599355
