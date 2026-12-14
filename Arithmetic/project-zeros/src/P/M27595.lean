module

public import P.M48366
public import P.M08298
public import P.M59365
public import P.M05239
public import P.M93615
public import P.M27565
public import P.M89852
public import P.M37316
public import P.M47971
public import P.M46637
public import P.M90428
import P.M59184

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w206120

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

theorem w890869 (q q' : ℕ) [NeZero q] [NeZero q'] :
    v527728 (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {p : ZMod q × ZMod q' // p.1 + ((p.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem w418025 {sc : w816080} (hT : w841544 sc) {dA d D' : ℝ} (w143579 : dA ≤ 2 * v670591 sc 2) (w579870 : 0 ≤ d)
    (w008639 : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * v670591 sc 2 +
      4 * v670591 sc 2 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * v670591 sc 2) + 4 * v670591 sc 2 ^ 2) :
    dA + d ≤ v670591 sc 3 := by
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w404670
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w404670
  set u : ℝ := sc.T ^ (1 / 5400 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow w857782 (by norm_num)
  have hu0 : 0 < u := by linarith
  have w462571 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 5400) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le]
    congr 1
    ring
  have hε : v670591 sc 2 = (u ^ 600)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold v670591
    norm_num
  have w208376 : v670591 sc 3 = (u ^ 200)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold v670591
    norm_num
  have w715732 : sc.T ^ (1 / 100 : ℝ) = u ^ 54 := by
    rw [← w462571]
    norm_num
  have w000959 : sc.T = u ^ 5400 := by
    rw [← w462571]
    norm_num
  have w911673 : (6 : ℝ) ≤ u ^ 73 := by
    by_contra hlt
    push_neg at hlt
    have h1 : (u ^ 73) ^ 74 ≤ 6 ^ 74 := pow_le_pow_left₀ (by positivity) hlt.le 74
    have h2 : u ^ 5400 ≤ (u ^ 73) ^ 74 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have h3 : (6 : ℝ) ^ 74 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have w414016 : sc.T < sc.T :=
      calc sc.T = u ^ 5400 := w000959
        _ ≤ (u ^ 73) ^ 74 := h2
        _ ≤ 6 ^ 74 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := w404670
    exact lt_irrefl _ w414016
  have w190247 : 6 * (u ^ 273)⁻¹ ≤ v670591 sc 3 := by
    rw [w208376, show u ^ 273 = u ^ 200 * u ^ 73 by ring, mul_inv]
    have ha : 0 < (u ^ 200)⁻¹ := by positivity
    have hb : u ^ 73 * (u ^ 73)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have w055743 : 0 < (u ^ 73)⁻¹ := by positivity
    have w588720 : 6 * (u ^ 73)⁻¹ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right w911673 w055743.le]
    nlinarith [mul_le_mul_of_nonneg_left w588720 ha.le]
  set ε := v670591 sc 2 with w262948
  set k : ℝ := (u ^ 273)⁻¹ with hk
  have w532320 : 0 < k := by positivity
  have w578897 : k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have w979281 : 1 ≤ u ^ 54 := one_le_pow₀ hu1
  have hs : sc.T ^ (1 / 100 : ℝ) * ε = k ^ 2 := by
    rw [w715732, hε, hk]
    field_simp
  have w989686 : ε * u ^ 54 = k ^ 2 := by rw [← hs, w715732, mul_comm]
  have w951981 : ε ≤ k ^ 2 := by
    rw [← w989686]
    exact le_mul_of_one_le_right hε0 w979281
  have w053627 : k ^ 2 ≤ 1 := by nlinarith
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 2 * u ^ 54 := by
    have w750152 : D' ^ 2 ≤ (u ^ 54) ^ 2 := pow_le_pow_left₀ w008639 (by rwa [w715732] at hD') 2
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ √((2 * u ^ 54) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [hs]
          nlinarith [mul_le_mul w979281 w979281 zero_le_one (by linarith)]
      _ = 2 * u ^ 54 := Real.sqrt_sq (by positivity)
  have h4 : 4 * ε * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 8 * k ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * ε)
    nlinarith [this, w989686]
  have hε2 : ε ^ 2 ≤ k ^ 2 := by nlinarith
  have w614156 : d ^ 2 ≤ (4 * k) ^ 2 := by
    have e1 : (4 * k) ^ 2 = 16 * k ^ 2 := by ring
    rw [e1]
    linarith [hd, h4, hε2, hs]
  have w780940 : d ≤ 4 * k := (pow_le_pow_iff_left₀ w579870 (by positivity) two_ne_zero).mp w614156
  have w058584 : k ^ 2 ≤ k := by nlinarith
  linarith

theorem w782163 {sc : w816080} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : sc.T⁻¹ ≤ θ) (w663229 : θ ≤ 1) (hT : w841544 sc)
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (w435889 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (w173335 : w.w514595 sc Q a) (w473444 : w.w514595 sc Q fun m μ => min (a m μ) θ)
    (w254456 : w.w514595 sc Q fun m μ => a m μ - θ) (w808425 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • a))
    (w067905 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)))
    (w788417 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ)))
    (w662194 : w.w514595 sc Q₂ fun m μ => min (a m μ) θ)
    {ζ : w551197 w sc q a} {w872185 : w551197 w sc q fun m μ => min (a m μ) θ}
    {w791017 : w551197 w sc q' fun m μ => a m μ - θ} {w595952 : w551197 w sc q fun m μ => a m μ - θ}
    {w704485 : w551197 w sc q ((1 / 2 : ℝ≥0) • a)}
    {w262807 : w551197 w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))}
    {w772550 : w551197 w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ))}
    (hζ : w464626 ζ) (w124710 : w464626 w872185) (w446229 : w464626 w791017) (w681382 : w464626 w595952) (w400598 : w464626 w704485)
    (w765011 : w464626 w262807) (w809160 : w464626 w772550) {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'}
    (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (w831599 Z (v036057 w.A.tow058570 2
        (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • w851296 w.A.tow058570 X' ⊞₂
          (2 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 X'))) (w872185.Y Z) ≤
      v670591 sc 3 := by
  have hU : ∀ V : w131897 → ZMod q × ZMod q', w369767 V →
      w369767 fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) :=
    w723595 (w890869 q q')
  have hF : ∀ V : w131897 → ZMod q × ZMod q', w369767 V → w369767 fun o => (V o).1 :=
    w723595 w668252
  have hS : ∀ V : w131897 → ZMod q × ZMod q', w369767 V → w369767 fun o => (V o).2 :=
    w723595 w650351
  let sh : ZMod q × ZMod q' → ZMod q := fun p => p.1 + ((p.2.val : ℕ) : ZMod q)
  let y₀ : w889322 w (ZMod q × ZMod q') := w062687 θ Prod.snd (ζ.tow889322.v663963 sh hU)
  let y₁ : w889322 w (ZMod q × ZMod q') := w062687 θ Prod.snd (w872185.tow889322.v663963 sh hU)
  let y₂ : w889322 w (ZMod q × ZMod q') := w595952.tow889322.v663963 sh hU
  let w206125 : w889322 w (ZMod q × ZMod q') := w062687 θ Prod.snd (w872185.tow889322.v663963 Prod.fst hF)
  let y₂' : w889322 w (ZMod q × ZMod q') := w791017.tow889322.v663963 Prod.snd hS
  have hsum : w623087 y₀ (add y₁ y₂) (2 * v670591 sc 2) := fun W hW =>
    w523470.w030784 (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ w869645 hq w173335 w473444 w254456 w808425
      w067905 w788417 hζ w124710 w681382 w400598 w765011 w809160 hW
  have hg₁ : w623087 (v815277 1 Prod.fst Prod.snd y₁) w206125 (v670591 sc 2) := fun W hW =>
    w523470.w135448 (Z := fun o => (W o).1) (X' := fun o => (W o).2) w663229 hT hQ w869645 hq w473444 hQ₂
      w435889 w662194 w124710 hW
  have hg₂ : w623087 (v815277 1 Prod.fst Prod.snd y₂) y₂' (v670591 sc 2) := fun W hW =>
    w523470.w235176 (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ w869645 hq w254456 w681382 w446229 hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (w206125.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * v670591 sc 2 :=
    w523470.w334466 hθ w663229 hT hQ w869645 hq w173335 w473444 w254456 w808425 hQ₂ w435889 w662194 w124710 w681382 w446229 w400598 w437781
  have w240261 : dist (w206125.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    w523470.w525761 w663229 hT hQ w869645 hq w473444 w254456 w124710 w446229 w437781
  have w536135 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have w801486 : 0 ≤ v670591 sc 2 := Real.rpow_nonneg w536135 _
  have hs0 : 0 ≤ sc.T ^ (1 / 100 : ℝ) * v670591 sc 2 := mul_nonneg (Real.rpow_nonneg w536135 _) w801486
  have hmid := w348364.w993161 w801486 hs0 hg₁ hg₂ w437781 hd
  have hA := w623087.v815277 2 Prod.fst Prod.snd hsum _ w437781
  have w489992 : w831599 Z ((add w206125 y₂').Y fun o => (Z o, X' o)) = w872185.Y Z :=
    w523470.w317919 (θ := θ) w872185 w791017 w437781
  have hnum := w418025 hT hA dist_nonneg dist_nonneg w240261 hmid
  have hlip := w181844.w207485 Z ((v815277 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o))
    ((add w206125 y₂').Y fun o => (Z o, X' o))
  rw [w489992] at hlip
  exact hlip.trans ((dist_triangle _ _ _).trans hnum)

end w920300.w648824.w206120

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w453285 : ∀ {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → w841544 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, w551197 w sc (q α) (a α)) (w872185 : ∀ α, w551197 w sc (q α) fun m μ => min (a α m μ) θ)
      (w791017 : ∀ α, w551197 w sc (q' α) fun m μ => a α m μ - θ)
      (w595952 : ∀ α, w551197 w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, w464626 (ζ α)) → (∀ α, w464626 (w872185 α)) → (∀ α, w464626 (w791017 α)) → (∀ α, w464626 (w595952 α)) →
    ∀ (w704485 : ∀ α, w551197 w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (w262807 : ∀ α, w551197 w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (w772550 : ∀ α, w551197 w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, w464626 (w704485 α)) → (∀ α, w464626 (w262807 α)) → (∀ α, w464626 (w772550 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.w514595 sc (Q α) (a α)) ∧ Nonempty (w.w514595 sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.w514595 sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.w514595 sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    w623087 (w792382 θ q' (w889322.v361912 fun α => (ζ α).tow889322)) (w889322.v361912 fun α => (w872185 α).tow889322)
      (v670591 sc 3 * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ hθ w663229 hT _ ζ w872185 w791017 w595952 hζ w124710 w446229 w681382 w704485 w262807 w772550 w400598 w765011 w809160
    hq hQ w869645 w513829 w400296 Q₂ _ hQ₂ w435889 w675204
  have w244091 : 0 ≤ v670591 sc 3 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have w137697 : w623087 (w792382 θ q' (w889322.v361912 fun α => (ζ α).tow889322)) (w889322.v361912 fun α => (w872185 α).tow889322)
      (√(∑ _α : σ, v670591 sc 3 ^ 2)) := by
    refine w523470.w826789 θ (e := fun _ => v670591 sc 3) (fun _ => w244091) (fun α Z X' w437781 => ?_)
    obtain ⟨w173335, w473444, w254456⟩ := w513829 α
    obtain ⟨w808425, w067905, w788417⟩ := w400296 α
    exact w206120.w782163 hθ w663229 hT (hq α) (hQ α) (w869645 α) (hQ₂ α) (w435889 α) w173335.some w473444.some w254456.some
      w808425.some w067905.some w788417.some (w675204 α).some (hζ α) (w124710 α) (w446229 α) (w681382 α) (w400598 α) (w765011 α)
      (w809160 α) w437781
  intro X hX
  refine (w137697 X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq w244091]
  ring

end w920300.w648824
