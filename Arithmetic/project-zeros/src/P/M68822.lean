module
public import P.M34069
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M20548
public import P.M35918
public import P.M22450
public import P.M53192
public import P.M78391
public import P.M35155
public import P.M64490
public import P.M40270
public import P.M84537
public import P.M99748
public import P.M81728
public import P.M07607
public import P.M79288
public import P.M20950

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355.w513008

open Classical

set_option maxHeartbeats 800000 in
theorem w454809 (hH : w416668) (hT : w920300.v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce →
    ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 0 ≤ A → ∃ c : ℕ,
    ∀ (c' : ℕ) (w201609 A₁ β B x η : ℝ) (n m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ) (w700772 w938284 w172159 w750103 : ℝ) (w : w178017) (sc : w816080)
      (h E ρ o ε U δ : ℝ),
    c ≤ c' → w665743.w864537 ce c' B x sc h → sc.n = n → 0 < β → β ≤ 1 / 500 → w875043 η f → w876736 cp m η f →
    (∀ ℓ k, f ℓ k ≤ m) → e₀ ≤ side → 0 ≤ E → 0 ≤ ε → 0 ≤ δ → 0 ≤ o →
    w109670 C w201609 A A₁ cp c x η n m ⌊cp * m / 2⌋₊ (Fintype.card Λ) side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
      ⌊Real.log (x ^ (-A₁)) / η⌋ w700772 w938284 w172159 w750103 sc.T h sc.Y E ρ o ε U δ →
    w996456 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : w737879 w sc h η β ⌊cp * m / 2⌋₊ (w761229 m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'')) (2 ^ eq₂) (2 ^ e₃)
        (w083648 f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * w161261 η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
          w201609 * h * Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (w201609 * ⌊cp * m / 2⌋₊ * Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (3 * sc.n * Real.log sc.Y) (U / 2) (w201609 * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''), w551197 w sc (2 ^ eq₂) ((w083648 f α).w321324 h η),
        (∀ α, w648824.w464626 (ζ α)) ∧
        w623087 S.y (w889322.v361912 fun α => (ζ α).tow889322)
          ((w201609 * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')))) := by
  obtain ⟨w833587, hK⟩ := w926758 hH
  obtain ⟨w956120, hU⟩ := w416246 hH hT
  obtain ⟨w725936, hS⟩ := w211609 hH
  obtain ⟨w672361, hM⟩ := w320753 hH
  refine ⟨max (max w833587 w956120) (max w725936 w672361), fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK⟩ := hK ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce) cp hcp
  obtain ⟨C₂, hC₂, hU⟩ := hU ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨C₃, w512983, hS⟩ := hS ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨C₄, w538917, hM⟩ := hM ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _)), fun A hA => ?_⟩
  obtain ⟨c₁, hK⟩ := hK (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨c₂, hU⟩ := hU (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_left _ _)) A hA
  obtain ⟨c₃, hS⟩ := hS (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨c₄, hM⟩ := hM (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro c' w201609 A₁ β B x η n m Λ _ _ _ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' w700772 w938284 w172159 w750103 w sc h E ρ o ε U δ
    hc' w978939 hn hβ w195375 w685318 w015358 hfm he₀ hE hε hδ ho hN w656390
  subst hn
  have w821773 : (1 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  have w819175 : (0 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := by linarith
  have hx1 : 1 ≤ x := hN.w050245
  have w879478 : (100 : ℝ) ≤ sc.T := hN.w487912
  have w404670 : (0 : ℝ) ≤ sc.T := by linarith
  have w420040 : (1 : ℝ) ≤ h := hN.w712866
  have w458178 : 0 < η := hN.w847600.w910063
  have w387727 : η ≤ 1 / 10000 := hN.w847600.w536597
  have w180663 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have w667311 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w251034 : (0 : ℝ) ≤ (max (max c₁ c₂) (max c₃ c₄) : ℕ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) w180663
  have w032394 : 0 ≤ w648824.v670591 sc 9 := Real.rpow_nonneg w404670 _
  have w752797 : w665743.w864537 ce (max (max c₁ c₂) (max c₃ c₄)) B x sc h := w920300.v468098.v426013.w924820 hx1 hc' w978939
  have hr1 : 1 ≤ ⌊cp * m / 2⌋₊ := hN.w067287
  have hrm : ⌊cp * m / 2⌋₊ < m := hN.w071357
  have hmn : m ≤ sc.n := hN.w206267
  have w732115 : w211475 η m (fun α : w761229 m ⌊cp * m / 2⌋₊ Λ => w285698 f α) := w947348 w015358 hfm
  have w298820 : m ≤ ((Fin.last m : Fin (m + 1)) : ℕ) + ⌊cp * m / 2⌋₊ := by simp
  haveI w068509 : Nonempty (w761229 m ⌊cp * m / 2⌋₊ Λ) := ⟨⟨(Classical.arbitrary Λ, Fin.last m), w298820⟩⟩
  have hN₀ : 1 ≤ N₀ := hN.w578742
  have w748697 : Nonempty (w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) := by
    obtain ⟨k⟩ := w068509
    exact ⟨(k, ⟨0, hN₀⟩)⟩
  obtain ⟨S₁⟩ := hK (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_left _ _)) w700772 B x w sc h η
    sc.n m ⌊cp * m / 2⌋₊ Λ f e₀ side N₀ κ E ρ o ε U δ w752797 hx1 rfl
    (w562075 hN.w847600 rfl le_rfl (by simp [Fintype.card_prod]))
    (by have := hN.clog; have : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _; linarith)
    hN.w655783 hrm hmn w685318 hfm hN.w265841 hN.w880545 he₀ hN.w069359 hN.w691323 hN.w043711 hE hN.w318681 hN.w462804 hε hN.w421817
    ho hN.w301840 hδ hN.w883062 hN.w185369 w656390
  have w824877 : Fintype.card ((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [Fintype.card_prod, Fintype.card_prod, w225010 m _ Λ hrm, Fintype.card_fin, Fintype.card_fin]
  have w281617 : (Fintype.card ((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [w824877]; push_cast; ring
  have hX₁ : 0 ≤ X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε := by
    unfold X₁
    have h1 : 0 ≤ ε * (sc.n : ℝ) * ((side : ℝ) * Real.log 2) ^ 2 := by
      have := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) sc.n); positivity
    exact mul_nonneg (mul_nonneg w819175 (by positivity)) (by nlinarith [sq_nonneg (sc.n : ℝ)])
  have w030415 := w011560 (fun α : (w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => w189047.w225257 (w285698 f α.1.1))
    (fun α j k => w197878 _ j k) w458178 w387727 m
  have w424868 : 0 ≤ ∑ α : (w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ, w189047.wt (w189047.w225257 (w285698 f α.1.1)) η m 0 (w355499 η) :=
    Finset.sum_nonneg fun α _ => w716387 _ w458178.le _ _ _
  have w882960 : (1 : ℝ) ≤ w700772 := by linarith [hN.w847600.ge]
  have w624311 : (1 : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := le_trans (one_le_pow₀ w882960) hN.w265841
  have w105040 : w211475 η m (fun α : (w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => w285698 f α.1.1) := by
    unfold w211475 at w732115 ⊢
    exact ⟨fun α k => w732115.1 α.1.1 k, fun α k => w732115.2 α.1.1 k⟩
  have w358275 : (0 : ℝ) ≤ side * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) w667311
  obtain ⟨S₂⟩ := hU (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_left _ _)) w938284 B x w sc h η m ⌊cp * m / 2⌋₊ (w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) κ
    (fun α => w285698 f α.1.1) (x ^ (-A₁)) side eq' e₁ _ _ _ _ _ _ (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)
    w752797 hx1 (w562075 hN.w049611 rfl le_rfl w824877.le) hN.clog hN.w760271 hr1 hrm.le (by exact_mod_cast hmn)
    w105040 w748697 (Real.rpow_pos_of_pos (by linarith) _) hN.w670280 hN.w111739 hN.w219194
    hN.side_eq hN.w289276 hN.w737259 hN.w418145 hN.w138376 hN.w150699 hN.w028921
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow w882960 w819175) w624311) hN.R₁
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) w424868) w358275)
      (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hX₁))
    (by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w030415 (by linarith : (0 : ℝ) ≤ h)) w358275
      have h2 := hN.D₁
      rw [w281617] at h1 ⊢
      linarith)
    hX₁ le_rfl
    (by unfold w555039; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg w404670 _))
    hN.w953446 (add_nonneg (mul_nonneg w819175 hε) w032394) hN.w258453 (add_nonneg (mul_nonneg w819175 hδ) w032394) hN.w630441
    (by linarith [hN.w185369]) S₁
  have w156174 : 0 ≤ w555039 N₀ κ sc.T o := by
    unfold w555039; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg w404670 _)
  have hκ : 0 < κ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero, Nat.cast_zero] at w624311; linarith
  have w355918 : Nonempty ((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) := by
    obtain ⟨g⟩ := w748697
    exact ⟨(g, ⟨0, hκ⟩)⟩
  have w704027 : (0 : ℝ) ≤ w938284 := by linarith [hN.w049611.ge]
  have w208858 : Fintype.card (((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, w824877, Fintype.card_fin]
  have w132578 : (Fintype.card (((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [w208858]; push_cast; ring
  have w383438 := w011560 (fun α : ((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1) => w476590 ⌊cp * m / 2⌋₊ (w285698 f α.1.1.1) α.2)
    (fun α j k => (w717778 hr1 (w732115.1 α.1.1.1) (w309892 w458178 w732115 α.1.1.1) α.2).2.1 j k) w458178 w387727 m
  have w170367 : 0 ≤ ∑ α : ((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1),
      w189047.wt (w476590 ⌊cp * m / 2⌋₊ (w285698 f α.1.1.1) α.2) η m 0 (w355499 η) :=
    Finset.sum_nonneg fun α _ => w716387 _ w458178.le _ _ _
  have w876650 : 0 ≤ w250094 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) := by unfold w250094; exact mul_nonneg w819175 (by positivity)
  have heq : (0 : ℝ) ≤ eq' * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) w667311
  have w177481 : (0 : ℝ) ≤ (max (max C₁ C₂) (max C₃ C₄)) * sc.n := mul_nonneg w819175 (Nat.cast_nonneg _)
  obtain ⟨S₃⟩ := hS (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_right _ _)) w172159 B x w sc h η m ⌊cp * m / 2⌋₊ ((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ)
    (fun α => w285698 f α.1.1) N' eq' e₁ e₁' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (w250094 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε))
    w752797 hx1 (w562075 hN.w395182 rfl le_rfl w208858.le) hN.clog hN.w840054 hr1 (by exact_mod_cast hmn)
    (by exact_mod_cast hrm.le.trans hmn) w105040 w355918 hN.w721048 hN.w386685 hN.w869817 hN.N'_le
    hN.w185822 hN.w784650 hN.w829895 hN.w323285 hN.w357791 hN.w234064 hN.w345227 hN.w555199 hN.w487691
    (Real.one_le_rpow (by linarith [hN.w049611.ge]) w819175) hN.R₂
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) w170367) heq)
      (mul_nonneg (mul_nonneg (mul_nonneg w819175 (by linarith)) (Nat.cast_nonneg _)) (add_nonneg hX₁ (by positivity))))
    (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hN.D₂
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w383438 (by linarith : (0 : ℝ) ≤ h)) heq
      rw [w132578] at h1 ⊢
      unfold w250094
      linarith)
    w876650 (le_of_eq (by unfold w250094; ring))
    (add_nonneg (mul_nonneg (mul_nonneg w819175 (by positivity)) w156174) (Real.rpow_nonneg w404670 _)) hN.w391950
    (add_nonneg (add_nonneg (mul_nonneg w819175 (add_nonneg (mul_nonneg w819175 hε) w032394))
      (mul_nonneg (mul_nonneg w819175 (by positivity)) w156174)) (Real.rpow_nonneg w704027 _)) hN.w579234 hN.w899517
    (add_nonneg (add_nonneg (mul_nonneg w819175 (add_nonneg (mul_nonneg w819175 hδ) w032394))
      (mul_nonneg (mul_nonneg w819175 (by positivity)) w156174)) (Real.rpow_nonneg w704027 _))
    (by linarith [hN.w148493]) (by linarith [hN.w185369])
    (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg w819175 (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg w819175 (by positivity)) w156174)) w032394)
    (div_nonneg w819175 w404670) (by norm_num) (by linarith [hN.w341468]) S₂
  have w217446 : (1 : ℝ) ≤ w172159 := by linarith [hN.w395182.ge]
  have w445833 : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow w217446 (by positivity)) hN.w869817
  have w681756 : 0 < N' := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at w445833; linarith
  have w720360 : Nonempty (((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') := by
    obtain ⟨g⟩ := w355918
    exact ⟨(g, ⟨0, w681756⟩)⟩
  have w238599 : Fintype.card ((((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, w824877, Fintype.card_fin, Fintype.card_fin]
  have w657840 : (Fintype.card ((((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [w238599]; push_cast; ring
  have w209319 := w011560 (fun α : (((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1) =>
      w620148 (w476590 ⌊cp * m / 2⌋₊ (w285698 f α.1.1.1.1) α.2) (1 / 2))
    (fun α j k => le_trans tsub_le_self
      ((w717778 hr1 (w732115.1 α.1.1.1.1) (w309892 w458178 w732115 α.1.1.1.1) α.2).2.1 j k)) w458178 w387727 m
  have w889479 : 0 ≤ ∑ α : (((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
      w189047.wt (w620148 (w476590 ⌊cp * m / 2⌋₊ (w285698 f α.1.1.1.1) α.2) (1 / 2)) η m 0 (w355499 η) :=
    Finset.sum_nonneg fun α _ => w716387 _ w458178.le _ _ _
  have w913219 : 0 ≤ w250094 (max (max C₁ C₂) (max C₃ C₄)) sc.n (w250094 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    unfold w250094 at w876650 ⊢; exact mul_nonneg w819175 (add_nonneg w876650 (by positivity))
  have w549954 : (0 : ℝ) ≤ eq₂ * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) w667311
  have w535445 : w211475 η m (fun α : (((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') => w285698 f α.1.1.1) := by
    unfold w211475 at w732115 ⊢
    exact ⟨fun α k => w732115.1 α.1.1.1 k, fun α k => w732115.2 α.1.1.1 k⟩
  have w453659 : h * (∑ α : (((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
        w189047.wt (w620148 (w476590 ⌊cp * m / 2⌋₊ (w285698 f α.1.1.1.1) α.2) (1 / 2)) η m 0 (w355499 η)) * (eq₂ * Real.log 2) +
      (max (max C₁ C₂) (max C₃ C₄)) * h * Fintype.card ((((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) * (w250094 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) ≤
      h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * m * (eq₂ * Real.log 2) +
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * w250094 (max (max C₁ C₂) (max C₃ C₄)) sc.n (w250094 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w209319 (by linarith : (0 : ℝ) ≤ h)) w549954
    rw [w657840] at h1 ⊢
    have h2 : (max (max C₁ C₂) (max C₃ C₄)) * h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) *
        (w250094 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) =
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * w250094 (max (max C₁ C₂) (max C₃ C₄)) sc.n (w250094 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
      conv_rhs => rw [w250094]
      ring
    linarith
  obtain ⟨S₄, ζ, hζ, w752278⟩ := hM (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_right _ _)) w750103 B x w sc h η β m ⌊cp * m / 2⌋₊
    (((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') (fun α => w285698 f α.1.1.1) N'' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (w250094 (max (max C₁ C₂) (max C₃ C₄)) sc.n (w250094 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)))
    w752797 hx1 (w562075 hN.w995895 rfl le_rfl w238599.le) hN.clog hβ w195375 hr1 hrm.le (by exact_mod_cast hmn)
    w535445 (fun α k hk => w594557 hcp w458178 w387727 hβ w195375 w015358 α.1.1.1 k hk) w720360 hN.w721048 hN.w868976
    hN.w075251 hN.w940899 hN.w092319
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow w217446 w819175) w445833) hN.R₃
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) w889479) w549954)
      (mul_nonneg (mul_nonneg (mul_nonneg w819175 (by linarith)) (Nat.cast_nonneg _)) (add_nonneg w876650 (by positivity))))
    (le_trans w453659 hN.D₃) w913219 (le_of_eq (by unfold w250094; ring))
    hN.w845317 hN.w543188
    (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [w453659]) (by norm_num))
      (Nat.cast_nonneg _)) hN.w201994)
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg w819175 (by positivity)) w156174) (Real.rpow_nonneg w404670 _)) (mul_nonneg (by norm_num) (Real.rpow_nonneg w404670 _))))
    hN.w846366 (mul_nonneg w819175 (add_nonneg (add_nonneg (add_nonneg (mul_nonneg w819175 (add_nonneg (mul_nonneg w819175 hε) w032394)) (mul_nonneg (mul_nonneg w819175 (by positivity)) w156174)) (Real.rpow_nonneg w704027 _)) w032394)) hN.w965650 (mul_nonneg w819175 (add_nonneg (add_nonneg (add_nonneg (mul_nonneg w819175 (add_nonneg (mul_nonneg w819175 hδ) w032394)) (mul_nonneg (mul_nonneg w819175 (by positivity)) w156174)) (Real.rpow_nonneg w704027 _)) w032394))
    (by linarith [hN.w211571]) (by linarith [hN.w185369])
    (mul_nonneg w819175 (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg w819175 (by positivity)) (Real.sqrt_nonneg _)) (mul_nonneg (mul_nonneg w819175 (by positivity)) w156174)) w032394) (div_nonneg w819175 w404670)) w032394))
    (mul_nonneg (mul_nonneg w819175 (Nat.cast_nonneg _)) (div_nonneg w819175 w404670))
    (mul_nonneg (mul_nonneg w819175 (Nat.cast_nonneg _)) (by positivity)) hN.w048356 S₃
  let w772004 : Fin (N₀ * κ * N' * N'') ≃ ((Fin N₀ × Fin κ) × Fin N') × Fin N'' :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))) (Equiv.refl _))
  let e' : w761229 m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'') ≃ (((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'' :=
    (Equiv.prodCongr (Equiv.refl _) w772004).trans ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _))) (Equiv.refl _)))
  let w188036 : w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'') ≃ ((((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1) := Equiv.prodCongr e' (Equiv.refl _)
  have w212273 : (Fintype.card (((((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := by rw [Fintype.card_congr w188036]
  have w149482 : (∑ α : ((((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1),
      w189047.wt (w515581 ⌊cp * m / 2⌋₊ (w285698 f α.1.1.1.1.1) α.2) η ⌊cp * m / 2⌋₊ 0 ⌈Real.log 1.9 / η⌉) =
      w161261 η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f := by
    unfold w161261
    exact (Fintype.sum_equiv w188036 _ _ fun α => rfl).symm
  have hc0 : (0 : ℝ) ≤ Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (⌊cp * m / 2⌋₊ : ℝ) + 1 := by positivity
  letI : DecidableEq ((((w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') := instDecidableEqProd
  obtain ⟨I', hI'⟩ := w556042 e' S₄
  obtain ⟨I'', w948653⟩ := w827267 I'
    (D' := h * w161261 η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
      w201609 * h * Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + sc.n ^ 2))
    (U' := U / 2)
    (R' := x * Real.sqrt (Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (ν' := Real.sqrt (w201609 * ⌊cp * m / 2⌋₊ * Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (by
      rw [w149482, w212273]
      have := mul_le_mul_of_nonneg_left hN.w255784
        (mul_nonneg (by linarith : (0 : ℝ) ≤ h) hc0)
      linarith)
    (by
      rw [w212273, Real.sqrt_mul hr0]
      have := mul_le_mul_of_nonneg_right hN.w075043 (Real.sqrt_nonneg (Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))
      linarith)
    hN.w091161
    (by
      rw [w212273, show (max (max C₁ C₂) (max C₃ C₄)) * Real.sqrt ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ)) =
        Real.sqrt ((max (max C₁ C₂) (max C₃ C₄)) ^ 2 * ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))) by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq w819175]]
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_right hN.w944007 hc0
      linarith)
    (by linarith [hN.w115089]) hN.w838963 hN.w220300 hN.w838945 hN.w523170
  refine ⟨I'', fun α => ζ (e' α.1, α.2), fun α => hζ _, ?_⟩
  rw [w948653]
  have w520164 := hI' ζ _ w752278
  refine fun X hX => (w520164 X hX).trans ?_
  rw [w212273]
  exact mul_le_mul_of_nonneg_right hN.w666352 (Real.sqrt_nonneg _)

end w920300.v599355.w148757
