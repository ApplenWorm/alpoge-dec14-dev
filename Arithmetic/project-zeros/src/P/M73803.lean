module

public import P.M23677
public import P.M44416
public import P.M70506
public import P.M99222
public import P.M03405
public import P.M98020
public import P.M97532
public import P.M06181
public import P.M97304
public import P.M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

namespace w952985

theorem w398058 {w : w178017} {sc : w816080} {q : ℕ} [NeZero q] {σ : Type}
    {F F' : σ → ℕ → ℝ → ℝ≥0} (hF : F = F') (ζ : ∀ α, w551197 w sc q (F α)) (hζ : ∀ α, w648824.w464626 (ζ α)) :
    ∃ ζ' : ∀ α, w551197 w sc q (F' α), (∀ α, w648824.w464626 (ζ' α)) ∧
      (fun α => (ζ' α).tow889322) = fun α => (ζ α).tow889322 := by
  subst hF
  exact ⟨ζ, hζ, rfl⟩

end w952985


theorem w219615 (hH : w416668) (hT : w920300.v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (q q' q₁ : ℕ) [NeZero q] [NeZero q'] [NeZero q₁] (w007812 : ℕ)
      (D R o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) → 1 ≤ r →
    r ≤ m → (m : ℝ) ≤ sc.n → w211475 η m g → 0 < η → η ≤ 1 / 10000 → Nonempty G → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ q₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log q) * Real.log sc.T) *
      (2 / 5 * h) ≤ w007812 → (w007812 : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : w908784 w sc h η (G × Fin κ) g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ ζ₁ : ∀ α : (G × Fin κ) × Fin (r + 1), w551197 w sc q₁ ((w684653 r η ⌊Real.log ε₁ / η⌋ α.2).w321324 h η),
      (∀ α, w648824.w464626 (ζ₁ α)) →
      Le w961946 (w748150 r S.st.y q' (Real.toNNReal (2 / 5 * h)) w007812)
        (v477383.add (w889322.w780036 (1 / 2)) (w889322.smul (1 / 2) (w889322.v361912 fun α => (ζ₁ α).tow889322)))
        ((C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + w648824.v670591 sc 9) *
          Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)))) := by
  obtain ⟨c₀, hTS⟩ := hT
  obtain ⟨C₁, hC₁, w041158⟩ := w952985.w402183
  refine ⟨max c₀ 20, fun ce hce => ?_⟩
  have w172688 : c₀ ≤ ce := le_of_max_le_left hce
  have w219738 : 20 ≤ ce := le_of_max_le_right hce
  obtain ⟨w834008, w825489, w908345, w375616⟩ := hTS ce w172688
  obtain ⟨cG, w374813⟩ := w952985.w535831 c₀ w908345
  obtain ⟨w327520, w105389⟩ := w952985.w190422 w825489 w908345
  obtain ⟨w240050, w438128, cN, hN⟩ := w952985.w511849 w825489 w908345
  obtain ⟨w110973, w879939, hE⟩ := w952985.w964559 w834008 w825489 C₁
  obtain ⟨C, w821773, w773521, w226095, hCE⟩ : ∃ C : ℝ, 1 ≤ C ∧ C₁ ≤ C ∧ w240050 ≤ C ∧ w110973 ≤ C :=
    ⟨max (max (max C₁ w240050) w110973) 1, le_max_right _ _,
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  obtain ⟨w151872, hI⟩ := w041158 C w773521 ce
  obtain ⟨c, w344235, w524755, w133564, w613851, w906234⟩ : ∃ c : ℕ, cG ≤ c ∧ w327520 ≤ c ∧ cN ≤ c ∧ w879939 ≤ c ∧ w151872 ≤ c :=
    ⟨cG + w327520 + cN + w879939 + w151872, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨C, w821773, c, ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ q q' q₁ _ _ _ w007812 D R o ε U δ hS hSt hr1 hrm hmn w531083 w458178 w387727 w748697 hε0
    w316566 w886349 hκ w985840 w142431 w467687 w874732 w656953 w569335 w424376 hD0 hD1 hR1 w116903 w122121 w522544 hU S ζ₁ hζ₁
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w735590 : 0 < sc.T := by linarith
  have w133326 : 0 < h := lt_of_lt_of_le (pow_pos w735590 c) hS.w712866
  have w615324 : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card G * κ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have w914767 : 1 ≤ Fintype.card G := Fintype.card_pos
  obtain ⟨w889606, w779923, w486733, w333139, w312361, w106278, w643445, w633919, w528228⟩ :=
    w374813 c w344235 ce w172688 w219738 B x Θ sc h η ε₁ _ hS hSt hε0 w316566 w886349
  obtain ⟨w156941, w263410, w145728, w612687, w715732, w641282, w671688, ⟨R₀, w488907, w028032⟩, w287887, w232560, w169478, hΛ, w812362⟩ :=
    w105389 c w524755 Θ sc h η ε₁ r κ (Fintype.card G) _ hSt w615324 hr1 w914767 hε0 w316566 w886349 hκ hS.w712866
  have w266877 : 1 ≤ q₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  obtain ⟨N, hN1, w410287, hN2, w360284, w880662, w443466⟩ :=
    hN C w226095 c w133564 sc.T ε₁ κ r q₁ q' w879478 hε0 w316566 hr1 w169478 w266877 w467687 w874732
  haveI : NeZero N := ⟨by omega⟩
  haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
  have w402867 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h5 : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by
      have w911673 := mul_le_mul h1 h4 zero_le_one (by positivity)
      have h7 := mul_le_mul w911673 h2 zero_le_one (by positivity)
      simpa using h7
    calc (q' : ℝ) = q' * 1 := (mul_one _).symm
      _ ≤ q' * (3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h5 h3
      _ = q' * 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by ring
      _ ≤ q := w985840
  have w423507 : (0 : ℝ) ≤ Θ := by linarith [hSt.ge]
  have w587115 : Real.log N ≤ max Θ w825489 := by
    have w595136 : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log w595136 (w410287.trans w402867)).trans (w142431.trans (le_max_left _ _))
  set kl : ℕ := ⌈Real.log ε₁⁻¹ / η⌉₊ with w794563
  set w202795 : ℕ := ⌈Real.log 2 / η⌉₊ with w407437
  have w735639 : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  obtain ⟨𝓔, -, hinj, w240261, w264725⟩ := w375616 w sc w779923 w106278 w643445 w633919 w528228 hS.w314360 w889606 ε₁ (max Θ w825489) r κ hε0 w316566
    (by rw [w486733]; linarith) hκ hr1 (hrm.trans (by exact_mod_cast hmn)) w156941 w263410 w145728 (hSt.w370372.trans (le_max_left _ _)) w715732 w641282 w671688
    (Real.toNNReal (2 / 5 * h)) kl kl w202795 le_rfl (by rw [w333139]) (by rw [w735639, w486733, w312361]) (by rw [w486733])
    (by rw [w486733]) N hN2 w587115
  obtain ⟨-, -, -, w974735⟩ := w264725 R₀ (by rw [w735639]; exact w488907) (by rw [w735639]; exact w028032)
  have hF : (fun α : (G × Fin κ) × Fin (r + 1) => (w684653 r η ⌊Real.log ε₁ / η⌋ α.2).w321324 h η) =
      fun α => v193216.w715442 w779923 kl kl w202795 (α.1.2, α.2) :=
    funext fun α => w952985.w002493 w779923 h η ε₁ r κ hr1 w486733 hε0 w316566 w312361 α.1.2 α.2
  obtain ⟨ζ, w635219, w093453⟩ := w952985.w398058 hF ζ₁ hζ₁
  have w896916 : (1 : ℝ) ≤ √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Fintype.card_pos
  have w909052 : (0 : ℝ) ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; positivity
  have w228539 : Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ w812362
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have w191634 : ∀ v : w047857.v617641, v477383.w790130 (w889322.smul (Filter.w364621 v)
      (v173046.v493246 (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (w255945 r S.st.y)))
      ((w007812 : ℝ) / ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ)) (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    intro v
    rw [w735639]
    exact hI c w906234 Θ B x w sc h η m r (G × Fin κ) g q q' w007812 D R o ε U δ hS hSt hr1 hrm hmn w531083 w985840 w142431 w569335
      w424376 hD0 hD1 hR1 ⟨⟨Classical.arbitrary G, ⟨0, by omega⟩⟩⟩ w116903 w122121 w522544 hU S v
  have hle : ∀ v : w047857.v617641, Le (v193216.w690536 (G := G) 𝓔 N)
      (v173046.v493246 (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (w255945 r S.st.y))
      (w889322.v361912 fun _ : G => v477383.w062687 ((0 : ℕ) : ℝ≥0) id (Filter.v211162 (w := w) r v (Filter.w877402 𝓔 N)))
      (w648824.v670591 sc 5 * √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) := fun v =>
    v477383.w879698 (by
      have hl := v193216.w296331.w421138 w889606 v 𝓔 N _ Θ hinj w240261 w360284 w402867 w142431 hSt.ge 0
        (by simpa using w423507) (by simpa using w287887) w812362 (w255945 r S.st.y)
      simpa only [Nat.cast_zero] using hl) (le_mul_of_one_le_right w909052 w896916)
  have hx := w974735 G (fun _ => q') (fun v => v173046.v493246 (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0
      (w255945 r S.st.y)) (fun _ => 0) (w648824.v670591 sc 5) (Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ))) _ 0
    w232560 w228539 hΛ (fun _ => by simp only [Nat.cast_zero]; exact le_max_of_le_left w423507) (fun _ => w360284)
    (fun v => v173046.w201624 (q' := fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 _ le_rfl) w007812
    (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) w191634 hle q₁ w880662 w443466 ζ w635219
  have h2 := v477383.w196144 hx ((10 * r : ℝ≥0)⁻¹)
  have hr0 : (r : ℝ≥0) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have ha : (10 * r : ℝ≥0)⁻¹ * (5 * r + v193216.w218967 fun _ : w047857.v617641 => ((0 : ℕ) : ℝ≥0)) = 1 / 2 := by
    simp only [v193216.w218967, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    field_simp
    ring
  have hb : (10 * r : ℝ≥0)⁻¹ * (5 * r) = 1 / 2 := by
    field_simp
    ring
  have h3 := v477383.w958393 h2 (w952985.w553693 _ _ _ _ _ ha hb _)
  rw [w093453] at h3
  refine v477383.w879698 h3 ?_
  have ha0 : (0 : ℝ) ≤ (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have w350689 : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
    rw [NNReal.coe_inv]
    push_cast
    apply inv_le_one_of_one_le₀
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  exact hE C hCE c w613851 sc Θ r ε₁ o _ _ hSt.ge hSt.pow_le hr1 hε0 w116903 (Nat.cast_nonneg _) ha0 w350689

end w920300.v599355
