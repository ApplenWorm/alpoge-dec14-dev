import Mathlib
import P.M16547
import P.M34019
import P.M48577
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w673484 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒰 : Finset κ} {c₀ : κ} (hc : c₀ ∈ 𝒰) {T : A}
    (hT : T ∈ w370598 X θ 𝒰) : ‖θ T‖ ≤ (2 + ‖w719675 θ c₀ 𝒰 T‖) * ‖θ T c₀‖ ∧
      ∀ k ∈ 𝒰, ‖θ T‖ ≤ (2 + ‖w719675 θ c₀ 𝒰 T‖) ^ (𝒰.card + 1) * ‖θ T k‖ := by
  classical
  set R := 2 + ‖w719675 θ c₀ 𝒰 T‖ with hR
  have w221876 : 0 < R := by positivity
  have h0 : 0 < ‖θ T c₀‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 hT.2 c₀ hc)
  have hle : ∀ j, ‖w719675 θ c₀ 𝒰 T j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (by linarith)
  have h1 : ∀ k, ‖θ T k‖ ≤ R * ‖θ T c₀‖ := fun k => by
    have := hle (some k)
    rwa [show w719675 θ c₀ 𝒰 T (some k) = θ T k / θ T c₀ from rfl, norm_div, div_le_iff₀ h0] at this
  have h2 : ‖θ T‖ ≤ R * ‖θ T c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 h1
  refine ⟨h2, fun k hk => h2.trans ?_⟩
  have h3 := hle none
  rw [show w719675 θ c₀ 𝒰 T none = θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k from rfl, norm_div,
    div_le_iff₀ (norm_pos_iff.2 hT.2), norm_pow, norm_prod, ← Finset.mul_prod_erase _ _ hk] at h3
  have h4 : ∏ j ∈ 𝒰.erase k, ‖θ T j‖ ≤ (R * ‖θ T c₀‖) ^ (𝒰.erase k).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h1 j
  rw [← Finset.card_erase_add_one hk] at h3 ⊢
  set n := (𝒰.erase k).card
  have h5 : ‖θ T c₀‖ ^ n * ‖θ T c₀‖ ≤ ‖θ T c₀‖ ^ n * (R ^ (n + 1) * ‖θ T k‖) := by
    calc _ = ‖θ T c₀‖ ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ R * (‖θ T k‖ * (R * ‖θ T c₀‖) ^ n) := h3.trans (by gcongr)
      _ = _ := by rw [mul_pow]; ring
  rw [pow_succ' R (n + 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h5 (pow_pos h0 n)) w221876.le

theorem w196870 {G : ℕ} {m : Type} [Fintype m] {U : w369767 G m} {φ : w541248 G → ℂ} (C : ℝ) (n : ℕ) (hC : 0 ≤ C)
    (h : ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * (2 + ‖U.x v‖) ^ n) : w733139 U φ := by
  rintro β ⟨-, hm, C', hC'⟩
  refine ⟨C * (2 + |C'|) ^ n + n * |C'|, fun u _ hu => ?_⟩
  have hu' : u ∈ v017302 := lt_of_lt_of_le one_pos hu
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu']
  calc ‖φ (β u)‖ ≤ C * ((2 + |C'|) * Real.exp (|C'| * u.im)) ^ n := (h _ (hm hu')).trans (by gcongr)
    _ = C * (2 + |C'|) ^ n * Real.exp (n * |C'| * u.im) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc]
    _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)

theorem w524012 : w620978 := by
  intro w841755 n0 w088230 w182488 w382937 w204465 w479509 w412151 w131620 g r M c 𝒯 hG f e N C hd hinv hgr
  refine ⟨{Φ ∈ F.w357546 (co M) | ∀ T ∈ w982834 g r, f T = 0 → Φ T = 0}, fun _ h => h.1, Set.ext fun w744651 =>
    ⟨fun h => ⟨h.1, fun Φ hΦ => hΦ.2 _ h.1 h.2⟩, fun h => ⟨h.1, by_contra fun hf => ?_⟩⟩⟩
  obtain ⟨w404670, w264725⟩ := h
  obtain ⟨𝒰, w619423, h𝒰⟩ := w052698 ((w841755 g r M c 𝒯 hG).off w744651 w404670)
  obtain ⟨c₀, hc₀⟩ := w619423.2 none
  obtain ⟨U, ⟨-, w976298, hx⟩, hU, w512847⟩ := (w204465 g r M c 𝒯 hG).2 𝒰 w619423 _ hc₀
  have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ w370598 (w982834 g r) (co M) 𝒰 := fun v => by rw [w976298]; rfl
  have hxp : ∀ v, U.x v = w719675 (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  have w121756 : w744651 ∈ w370598 (w982834 g r) (co M) 𝒰 := ⟨w404670, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have w652731 : ∀ T ∈ w370598 (w982834 g r) (co M) 𝒰, w074208 T ∈ U.Ω := fun T h => by rwa [hO, w809892 h.1.1]
  have w713276 : ∀ v ∈ U.Ω, co M (sym v) (none, c₀) ≠ 0 := fun v w573381 => Finset.prod_ne_zero_iff.1 ((hO v).1 w573381).2 _ hc₀
  obtain ⟨P, hP⟩ := w512847 ⟨_, w652731 _ w121756⟩
  obtain ⟨k, hk⟩ := (w204465 g r M c 𝒯 hG).1 (none, c₀) (w074208 w744651) (hU.mem _ (w652731 _ w121756)) (w713276 _ (w652731 _ w121756))
  have hk' : Function.Injective (fderiv ℂ (fun y p => U.x y (some (k p))) (w074208 w744651)) := by rw [hx]; exact hk
  obtain ⟨w825371, -, 𝓗, hH, -, -, w734129, -⟩ := w382937 g r
  let φ : w541248 (g + r) → ℂ := fun v => f (sym v) / co M (sym v) (none, c₀) ^ e
  have w827762 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v' = U.x v → φ v' = φ v := fun v w573381 v' hv' h => by
    have h1 := w713276 v w573381
    have h2 := w713276 v' hv'
    have := hinv _ (hU.mem v w573381) _ (hU.mem v' hv') (co M (sym v') (none, c₀) / co M (sym v) (none, c₀))
      (funext fun j => by
        have h3 : co M (sym v') j / _ = co M (sym v) j / _ := congrFun ((hxp v').symm.trans (h.trans (hxp v))) (some j)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← h3, div_mul_cancel₀ _ h2])
    simp only [φ, this, div_pow]
    field_simp
  have w628694 := w088230 _ (fun v => f (sym v)) _ w825371 (DifferentiableOn.comp (f := fun v i j => sym v i j) hd
    (fun v _ => (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      (w339855 analyticAt_id i j).differentiableAt).differentiableWithinAt) fun v w573381 => w573381)
  have hφ : AnalyticOnNhd ℂ φ U.Ω := fun v w573381 => (w628694 v (hU.mem v w573381)).div
    ((((hH _).1 (w734129 M _)).1 v (hU.mem v w573381)).pow e) (pow_ne_zero _ (w713276 v w573381))
  have w123776 : w733139 U φ := w196870 |C| ((𝒰.card + 1) * 4 ^ g * N + e) (abs_nonneg _) fun v w573381 => by
    obtain ⟨h1, h2⟩ := w673484 hc₀ ((hO v).1 w573381)
    rw [← hxp] at h1 h2
    obtain ⟨T, hT, hT'⟩ := w619423.1
    set R := 2 + ‖U.x v‖ with hR
    have w043364 : 2 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
    have h3 := hgr _ (hU.mem v w573381) T hT (R ^ ((𝒰.card + 1) * 4 ^ g))
      (w043364.trans (le_self_pow₀ (by linarith) (by positivity))) (by
        rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)) (fun o => by
        obtain ⟨j, hj⟩ := w619423.2 o
        exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
          (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity)))
    simp only [φ]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (w713276 v w573381)) e), pow_add, pow_mul R _ N,
      ← mul_assoc, mul_assoc _ (R ^ e), ← mul_pow]
    exact h3.trans (by gcongr; exact le_abs_self _)
  obtain ⟨halg, w067769⟩ := w479509 _ _ U P (fun p => some (k p)) hP hU.conn
  have w096076 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (w177209 γ v) = φ v := fun γ hγ v w573381 =>
    w827762 v w573381 _ (U.w050415 γ hγ v w573381).1 (U.w050415 γ hγ v w573381).2
  obtain ⟨U', -, w492681, hx'⟩ := w412151 _ _ Unit U (fun _ => 1) (fun v _ => φ v) analyticOnNhd_const
    (fun v w573381 => analyticAt_pi_iff.2 fun _ => hφ v w573381.1) fun γ hγ v w573381 _ => ⟨rfl, funext fun _ => w096076 γ hγ v w573381⟩
  have w421614 : U'.Ω = U.Ω := by rw [w492681]; simp
  obtain ⟨P', -, hP'⟩ := w131620 _ _ U' (fun p => .inl (some (k p))) (w421614 ▸ hU.conn)
    ⟨w074208 w744651, w421614 ▸ w652731 _ w121756, by rw [hx']; exact hk'⟩ (by
      rw [w421614, hx']
      rintro (j | _ | j)
      · exact halg j
      · exact ((n0 _ _ U.Ω _).2.1 1).congr fun _ _ => by simp
      · exact w067769 _ (w652731 _ w121756) hk' φ hφ w096076 w123776)
  rw [w421614, hx'] at hP'
  let ζ : Option Unit → ℂ := fun o => o.elim 1⁻¹ fun _ => 0
  have hz : Sum.elim (U.x (w074208 w744651)) ζ ∉ MvPolynomial.zeroLocus ℂ P' := by
    rw [hP']
    rintro ⟨v, w573381, h⟩
    have h1 : φ v = 0 := congrFun h (.inr (some ()))
    rw [w827762 _ (w652731 _ w121756) v w573381 (funext fun j => congrFun h (.inl j))] at h1
    simp only [φ, w809892 w404670.1] at h1
    exact div_ne_zero hf (pow_ne_zero _ ((h𝒰 _).1 hc₀)) h1
  obtain ⟨Q, hQ, w307765⟩ : ∃ Q ∈ P', MvPolynomial.aeval (Sum.elim (U.x (w074208 w744651)) ζ) Q ≠ 0 := by
    by_contra h
    exact hz fun Q hQ => by_contra fun h1 => h ⟨Q, hQ, h1⟩
  have hq : ∀ y, MvPolynomial.eval y (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q) =
      MvPolynomial.aeval (Sum.elim y ζ) Q := fun y => by
    rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext j
    rcases j with j | j <;> simp
  obtain ⟨Φ, hΦ, w120671⟩ := (w182488 _ _ (w982834 g r) (co M) 𝒰 _ hc₀).1
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q)
  refine (w120671 w744651 w404670).2 ⟨w121756, by rwa [hq, ← w809892 w404670.1, ← hxp]⟩ (w264725 Φ ⟨hΦ, fun T hT h0 => by_contra fun h1 => ?_⟩)
  obtain ⟨h2, h3⟩ := (w120671 T hT).1 h1
  rw [hq, ← w809892 hT.1, ← hxp] at h3
  refine h3 ((hP' ▸ ⟨w074208 T, w652731 T h2, ?_⟩ : _ ∈ MvPolynomial.zeroLocus ℂ P') Q hQ)
  simp only [φ, w809892 hT.1, h0, zero_div]
  rfl

theorem w521492 {g r : ℕ} (M : ℕ) (T : w300491 (g + r)) (c : w529675 g M) : co M T (none, c) = w814753 M (v918804 T) c := by
  unfold co v956908 w814753 w456816
  refine tsum_congr fun n => ?_
  simp [dotProduct, mulVec, Fin.sum_univ_add, v918804]

theorem w331566 : w535675 := by
  intro good _ w841755 w513187 w382937 w204465 w042383 w050705 w965897 w580079 w299775 w131620 g
  classical
  obtain ⟨M₀, w646646, w378092⟩ := good g
  refine ⟨M₀, w646646, fun M hM hd r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩⟩
  obtain ⟨c, 𝒯, hG⟩ := w378092 M hM hd
  obtain ⟨c', w942810, hG'⟩ := w378092 (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have w889174 : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.w441847.2.1
  let up : w247873 g r M → w247873 g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have w974735 : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, w734129, hpure⟩ := w382937 g r
  let Ok : Finset (w247873 g r (M * M)) × (w612121 (g + r) → w247873 g r M) × w529675 g M × (Fin g → w529675 g M) × (Fin r → w529675 g M) →
      w541248 (g + r) → Prop := fun i v => (w524132 w942810 i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ w370598 (w982834 g r) (co (M * M)) i.1 ∧ (w310518 M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.v343061 (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : w122178 g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨w619423, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, w890298, hU, w512847⟩ := (w204465 g r _ c' w942810 hG').2 𝒰 w619423 _ hc₀
    obtain ⟨𝓜, w245098, hinv, w123776, hM'⟩ := w042383 g r _ c' w942810 hG' 𝒰 w619423 _ hc₀ U w890298 hU
    obtain ⟨hΓ, w976298, hx⟩ := w890298
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ w370598 (w982834 g r) (co (M * M)) 𝒰 := fun v => by rw [w976298]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.v343061 (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [w719675, Option.elim, F.v343061, w974735]
    have w713276 : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v w573381 j hj =>
      w974735 _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 w573381).2 _ hj
    have w965683 : ∀ v ∈ U.Ω, w814753 M (v918804 (sym v)) θ ≠ 0 := fun v w573381 => w521492 M _ θ ▸ w713276 v w573381 _ hθ
    obtain ⟨P, hP⟩ := w512847 ⟨v1, (hO _).2 hv1.1⟩
    have w008207 := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have w368208 := hinv _ hθ
    simp only [w974735] at w368208
    obtain ⟨w451795, -, n, hn, hw⟩ := w965897 g r M _ c' w942810 hG' hM w889174 (by rw [sq]) θ y k
    obtain ⟨δ, hδ, w345261, w522544, hC⟩ := w580079 _ _ U _ 𝓜 w008207 (w310518 M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := w245098 _ ((hH _).1 (hpure _ ((w513187 g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : w541248 (g + r), sym (w074208 (v918804 (sym v))) = v918804 (sym v) := fun v =>
              w809892 (by rw [v918804, transpose_submatrix, w620206])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [w310518, of_apply, Fin.addCases_left, ← w521492, div_eq_mul_inv (w901389 _ _ _)]
            exact 𝓜.mul_mem h1 w368208
          · simp only [w310518, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact w874083 _
        · simp only [w310518, of_apply, Fin.addCases_right]
          exact w008207.w107538 _ (𝓜.mul_mem (w245098 _ ((hH _).1 (w734129 M _))) w368208) _)
      (𝓜.pow_mem w368208 _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := w451795 γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v w573381 => ⟨hl v (hU.mem v w573381) (w965683 v w573381), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v w573381)
        have w911673 := U.w795163 γ hγ v w573381
        have h7 := w965683 v w573381
        simp only [w521492]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have w112801 : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, w522544 v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (w713276 v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := w112801 v1 ⟨⟨w619423, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, w342198, w734784, w868705, w690237⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, w694113, w033666, w574061, w727708, w586233, w734877⟩ := w299775 _ _ U v1 C δ (w008207.w464246 δ hδ) w734784
      (hCf ▸ (w008207.alg δ hδ w345261).mono C.sub) fun γ hγ v w573381 => ⟨w345261 γ hγ v (C.sub w573381), (w690237 γ hγ).1 v w573381⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => w586233 v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, w734784]; exact (w123776 δ hδ).2
    have w264725 : C'.W = U'.Ω := w694113.trans e2.symm
    obtain ⟨P', hP'⟩ := w131620 _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.w667821 v1 C'.mem⟩ (w264725 ▸ C'.w846424)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.w462907, fun v w573381 => hU.mem v (hsub w573381), ?_,
      fun v w573381 v' hv' h => e1 ▸ hU.sep v (hsub w573381) v' (hsub hv') (funext fun j => by rw [← w586233, ← w586233, h]), hcon⟩,
      ⟨⟨w264725, w033666.trans w342198⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (w734877 a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v w573381 => ⟨w713276 v (hsub w573381) _ hc₀, fun j => (w586233 v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [w727708, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.w609506
      refine ⟨|K|, fun v w573381 i j => (hK v (hsub w573381) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [w574061]
      exact (w690237 γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v w573381 => h.2 v (hsub w573381)⟩
    · rw [w574061]
      exact (w123776 _ (w868705 i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, w734784]
      exact w112801 v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v w573381 h0 => ?_⟩
  obtain ⟨𝒰, w619423, h𝒰⟩ := w052698 ((w841755 g r _ c' w942810 hG').off _ w573381)
  obtain ⟨f, hf⟩ := (w204465 g r M c 𝒯 hG).1 c₀ v w573381 h0
  choose k hk using ((w841755 g r M c 𝒯 hG).off _ w573381).2
  have h2 : sym (w074208 (v918804 (sym v))) = v918804 (sym v) := w809892 w573381.2.1
  obtain ⟨y, hy⟩ := (w050705 g M hM w889174).1 (w074208 (v918804 (sym v))) (by show sym _ ∈ w499241 g; rw [h2]; exact w573381.2)
  rw [h2] at hy
  have w112801 : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨w619423, (h𝒰 _).2 (by rwa [w974735]), (h𝒰 _).2 (by rw [w974735]; exact hk none)⟩,
      ⟨w573381, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (w965897 g r M _ c' w942810 hG' hM w889174 (by rw [sq]) _ y _).2.1 v w573381 (w521492 M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, w112801⟩, rfl⟩, hX _ v w112801⟩

end w228282.w468798
