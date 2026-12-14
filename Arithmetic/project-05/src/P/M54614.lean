module
public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

namespace w746519

def w536733 (K : Type) [CommRing K] [Algebra ℚ K] : w260135 →+* K[X][X] :=
  mapRingHom (mapRingHom (algebraMap ℚ K))

@[simp] theorem w515685 (K : Type) [CommRing K] [Algebra ℚ K] : w536733 K (C X) = C X := by
  simp [w536733]

@[simp] theorem w720163 (K : Type) [CommRing K] [Algebra ℚ K] : w536733 K X = X := by
  simp [w536733]

theorem v581351 {A : Type*} [Semiring A] {u v : w260135 →+* A} (h₁ : u (C X) = v (C X))
    (h₂ : u X = v X) : u = v := by
  have hC : u.comp C = v.comp C :=
    Polynomial.ringHom_ext (fun a => RingHom.congr_fun
      (RingHom.ext_rat ((u.comp C).comp C) ((v.comp C).comp C)) a) h₁
  exact Polynomial.ringHom_ext (fun p => RingHom.congr_fun hC p) h₂

theorem w440507 {K A : Type} [Field K] [Algebra ℚ K] [CommRing A] [Algebra K A]
    (w : w260135 →+* A) (a b : A) (ha : w (C X) = a) (hb : w X = b) (g : w260135) :
    aevalAeval a b (w536733 K g) = w g :=
  RingHom.congr_fun (v581351 (u := (aevalAeval a b : K[X][X] →ₐ[K] A).toRingHom.comp (w536733 K))
    (v := w) (by simp [ha]) (by simp [hb])) g

theorem w038545 {K : Type} [CommRing K] [Algebra ℚ K] (w : w260135 →+* K) (a b : K)
    (ha : w (C X) = a) (hb : w X = b) (g : w260135) : (w536733 K g).evalEval a b = w g :=
  RingHom.congr_fun (v581351 (u := (evalEvalRingHom a b).comp (w536733 K)) (v := w)
    (by simp [ha]) (by simp [hb])) g

theorem w630803 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (O : ValuationSubring Ω) (hO : ∀ c : K, algebraMap K Ω c ∈ O) {z : Ω}
    (hz : IsAlgebraic K z) : z ∈ O := by
  obtain ⟨p, hm, hp⟩ := hz.isIntegral
  let g : K →+* O := (algebraMap K Ω).codRestrict O hO
  have hg : (algebraMap O Ω).comp g = algebraMap K Ω := RingHom.ext fun _ => rfl
  have hint : IsIntegral O z := ⟨p.map g, hm.map g, by rw [eval₂_map, hg]; exact hp⟩
  have w573381 : O.valuation.Integers O :=
    ⟨Subtype.val_injective, fun x => (O.valuation_le_one_iff x).2 x.2,
      fun {x} h => ⟨⟨x, (O.valuation_le_one_iff x).1 h⟩, rfl⟩⟩
  exact (O.valuation_le_one_iff z).1 (w573381.mem_of_integral hint)

theorem w884794 {K : Type} [Field K] [CharZero K] (m m' : Module ℚ K)
    (D : @Derivation ℚ K K _ _ _ _ _ m) :
    ∃ D' : @Derivation ℚ K K _ _ _ _ _ m', ∀ z, D' z = D z := by
  obtain rfl : m = m' := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

theorem w639631 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (τ : K →+* PowerSeries K) (hτ : ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial)
    {x : K} (hx : D x = 1) : τ x = PowerSeries.C x + PowerSeries.X := by
  ext m
  rw [hτ]
  rcases m with _ | _ | m
  · simp
  · simp [hx]
  · rw [Function.iterate_succ_apply, hx, Function.iterate_succ_apply, D.map_one_eq_zero,
      Function.iterate_fixed (map_zero D)]
    simp [PowerSeries.coeff_X]

theorem w747890 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (τ : K →+* PowerSeries K) (hτ : ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial)
    {t : K} (ht : D t = 0) : τ t = PowerSeries.C t := by
  ext m
  rw [hτ]
  rcases m with _ | m
  · simp
  · rw [Function.iterate_succ_apply, ht, Function.iterate_fixed (map_zero D)]
    simp

theorem w468586 {g : w260135} (hg : g ≠ 0) : ∃ a b : ℚ, g.evalEval a b ≠ 0 := by
  by_contra! h
  apply hg
  ext m : 1
  apply Polynomial.funext
  intro a
  have h0 : g.map (evalRingHom a) = 0 := Polynomial.funext fun b => by
    rw [map_evalRingHom_eval, h, eval_zero]
  have := congrArg (fun p => p.coeff m) h0
  simpa [coeff_map] using this

theorem w741993 (x' y' : E) :
    ∃ p q r : w260135, r ≠ 0 ∧ ι p = x' * ι r ∧ ι q = y' * ι r := by
  obtain ⟨p₁, r₁, hr₁, rfl⟩ := IsFractionRing.div_surjective (A := w260135) x'
  obtain ⟨q₁, r₂, hr₂, rfl⟩ := IsFractionRing.div_surjective (A := w260135) y'
  have h₁ : algebraMap w260135 E r₁ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr₁
  have h₂ : algebraMap w260135 E r₂ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr₂
  refine ⟨p₁ * r₂, q₁ * r₁, r₁ * r₂,
    mul_ne_zero (nonZeroDivisors.ne_zero hr₁) (nonZeroDivisors.ne_zero hr₂), ?_, ?_⟩ <;>
  · simp only [ι, map_mul]
    field_simp

theorem w183413 (f : w260135) {x' y' : E} (h : (w536733 E f).evalEval x' y' = ι f)
    (w713276 : (x', y') ≠ (ι (C X), ι X)) : ¬ Function.Injective (ev f) := by
  obtain ⟨p, q, r, hr, hp, hq⟩ := w741993 x' y'
  have w445336 : ι r ≠ 0 := fun h0 => hr (IsFractionRing.injective w260135 E (h0.trans (map_zero _).symm))
  have w399197 : r * (p - C X * r) ≠ 0 ∨ r * (q - X * r) ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨h₁, h₂⟩
    rw [mul_eq_zero, sub_eq_zero] at h₁ h₂
    apply w713276
    have e₁ : x' = ι (C X) := by
      rcases h₁ with h₁ | h₁
      · exact absurd h₁ hr
      · apply mul_right_cancel₀ w445336
        rw [← hp, h₁]
        simp [ι]
    have e₂ : y' = ι X := by
      rcases h₂ with h₂ | h₂
      · exact absurd h₂ hr
      · apply mul_right_cancel₀ w445336
        rw [← hq, h₂]
        simp [ι]
    rw [e₁, e₂]
  obtain ⟨a, b, hra, hab⟩ : ∃ a b : ℚ, r.evalEval a b ≠ 0 ∧
      ((p - C X * r).evalEval a b ≠ 0 ∨ (q - X * r).evalEval a b ≠ 0) := by
    rcases w399197 with h0 | h0
    · obtain ⟨a, b, h1⟩ := w468586 h0
      rw [evalEval_mul, mul_ne_zero_iff] at h1
      exact ⟨a, b, h1.1, Or.inl h1.2⟩
    · obtain ⟨a, b, h1⟩ := w468586 h0
      rw [evalEval_mul, mul_ne_zero_iff] at h1
      exact ⟨a, b, h1.1, Or.inr h1.2⟩
  let M : Submonoid w260135 := Submonoid.powers r
  let L := Localization M
  have w413384 : Function.Injective (algebraMap w260135 L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  have w090448 : ∀ s : M, IsUnit (algebraMap w260135 E s) := fun s => by
    obtain ⟨m, hm⟩ := s.2
    rw [← hm, map_pow]
    exact (IsUnit.mk0 _ w445336).pow m
  have w298011 : ∀ s : M, IsUnit (evalEvalRingHom a b s) := fun s => by
    obtain ⟨m, hm⟩ := s.2
    rw [← hm, map_pow]
    exact (IsUnit.mk0 _ hra).pow m
  let ψ : L →+* E := IsLocalization.lift (M := M) (S := L) w090448
  let σ : L →+* ℚ := IsLocalization.lift (M := M) (S := L) w298011
  have w680781 : Function.Injective ψ :=
    (IsLocalization.lift_injective_iff w090448).2 fun u v =>
      w413384.eq_iff.trans (IsFractionRing.injective w260135 E).eq_iff.symm
  let X' : L := IsLocalization.mk' L p (⟨r, Submonoid.mem_powers r⟩ : M)
  let Y' : L := IsLocalization.mk' L q (⟨r, Submonoid.mem_powers r⟩ : M)
  have w727592 : ψ X' = x' := (IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_comm]; exact hp)
  have w566468 : ψ Y' = y' := (IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_comm]; exact hq)
  have w938694 : σ X' = p.evalEval a b / r.evalEval a b :=
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simp [mul_div_cancel₀ _ hra])
  have w943716 : σ Y' = q.evalEval a b / r.evalEval a b :=
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simp [mul_div_cancel₀ _ hra])
  have hL : (w536733 L f).evalEval X' Y' = algebraMap w260135 L f := by
    apply w680781
    have h1 := w038545 (K := E) (ψ.comp ((evalEvalRingHom X' Y').comp (w536733 L))) x' y'
      (by simp [w727592]) (by simp [w566468]) f
    rw [IsLocalization.lift_eq]
    exact h1.symm.trans h
  have h1 : f.evalEval (σ X') (σ Y') = σ ((w536733 L f).evalEval X' Y') :=
    RingHom.congr_fun (v581351 (u := evalEvalRingHom (σ X') (σ Y'))
      (v := σ.comp ((evalEvalRingHom X' Y').comp (w536733 L))) (by simp) (by simp)) f
  have h2 : σ (algebraMap w260135 L f) = f.evalEval a b := IsLocalization.lift_eq w298011 f
  have w107972 : ev f (σ X', σ Y') = ev f (a, b) := by
    change f.evalEval (σ X') (σ Y') = f.evalEval a b
    rw [h1, hL, h2]
  intro hinj
  have h3 := Prod.ext_iff.1 (hinj w107972)
  simp only [w938694, w943716] at h3
  rw [div_eq_iff hra, div_eq_iff hra] at h3
  rcases hab with h4 | h4
  · apply h4
    simp [evalEval_C, h3.1]
  · apply h4
    simp [h3.2]

end w746519

open w746519 in
theorem w763833 : w746519 := by
  intro w184031 w413696 hPR hQR w060663 hLP f φ hm hC w982678
  obtain ⟨hli, ⟨i₀, hi₀⟩, w937357⟩ := w982678
  have hd : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.2 fun h0 => (h0 ▸ i₀).elim0
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n + 1 := ⟨f.natDegree - 1, by omega⟩
  obtain ⟨D₀, w367607, -, w154412⟩ := w184031 f hd hC
  obtain ⟨D, hD⟩ := w884794 (K := E) _ Algebra.toModule D₀
  have w252782 : D (ι (C X)) = 1 := by rw [hD, w367607]
  have w732115 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := fun z => by rw [hD, w154412]
  let φ' : Fin (n + 1) → w260135 := fun i => φ (Fin.cast hn.symm i)
  have w382661 : LinearIndependent ℚ⟮ι f⟯ fun i => ι (φ' i) :=
    hli.comp (Fin.cast hn.symm) (Fin.cast_injective _)
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := w413696 E D ℚ⟮ι f⟯ n (fun i => ι (φ' i)) w732115 w382661
  obtain ⟨τ, hτ⟩ := w060663 E D
  have w040810 := w639631 D τ hτ w252782
  have w965594 : τ (ι f) = PowerSeries.C (ι f) :=
    w747890 D τ hτ ((w732115 _).2 (mem_adjoin_simple_self ℚ (ι f)))
  have w980622 : ∀ g : w260135, aevalAeval (τ (ι (C X))) (τ (ι X)) (w536733 E g) = τ (ι g) := fun g =>
    w440507 (τ.comp (algebraMap w260135 E)) _ _ rfl rfl g
  have hη : PowerSeries.constantCoeff (τ (ι X)) = ι X := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ]
    simp
  let F : E[X][X] := w536733 E f - C (C (ι f))
  let Φ : E[X][X] := ∑ i, C (C (c i)) * w536733 E (φ' i)
  have w681542 : (w536733 E f).Monic := hm.map _
  have w549245 : (w536733 E f).natDegree = n + 1 := by
    rw [← hn]
    exact hm.natDegree_map _
  have w591794 : F.natDegree = n + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, w549245]; omega), w549245]
  have w115941 : F.Monic := w681542.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree w681542.ne_zero, w549245]
    exact_mod_cast Nat.succ_pos n))
  have hF0 : aevalAeval (PowerSeries.C (ι (C X)) + PowerSeries.X) (τ (ι X)) F = 0 := by
    rw [← w040810]
    simp only [F, map_sub, w980622, w965594, aevalAeval_C, aeval_C, PowerSeries.algebraMap_eq, sub_self]
  have w197245 : (derivative F).evalEval (ι (C X)) (PowerSeries.constantCoeff (τ (ι X))) ≠ 0 := by
    have h1 : derivative F = w536733 E (derivative f) := by
      simp [F, w536733, derivative_map]
    rw [hη, h1, w038545 (algebraMap w260135 E) (ι (C X)) (ι X) rfl rfl]
    intro h0
    have h2 := derivative_eq_zero.1
      (IsFractionRing.injective w260135 E (h0.trans (map_zero _).symm))
    omega
  have hcoeff : ∀ j, PowerSeries.coeff j (aevalAeval (τ (ι (C X))) (τ (ι X)) Φ) =
      (∑ i, c i * D^[j] (ι (φ' i))) / j.factorial := by
    intro j
    simp only [Φ, map_sum, map_mul, aevalAeval_C, aeval_C, w980622, PowerSeries.algebraMap_eq,
      PowerSeries.coeff_C_mul, hτ, Finset.sum_div, mul_div_assoc]
  have w472461 : (aevalAeval (PowerSeries.C (ι (C X)) + PowerSeries.X) (τ (ι X)) Φ).order = n := by
    rw [← w040810, PowerSeries.order_eq_nat]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hcoeff]
      exact div_ne_zero hc₂ (by exact_mod_cast n.factorial_ne_zero)
    · rw [hcoeff, hc₁ j hj, zero_div]
  have hunit : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω]
      (O : ValuationSubring Ω) (x₀ ρ : Ω), (∀ c : E, algebraMap E Ω c ∈ O) → x₀ ∉ O →
      aevalAeval x₀ ρ F = 0 → O.valuation (aevalAeval x₀ ρ Φ / x₀) = 1 := by
    intro Ω _ _ _ _ O x₀ ρ hO hx hF
    have hQ : ∀ g : w260135, aevalAeval x₀ ρ (w536733 E g) = aevalAeval x₀ ρ g := fun g =>
      w440507 (aevalAeval x₀ ρ : w260135 →ₐ[ℚ] Ω).toRingHom x₀ ρ (by simp) (by simp) g
    have hfx : aevalAeval x₀ ρ f = algebraMap E Ω (ι f) := by
      rw [← hQ, ← sub_eq_zero]
      simpa [F] using hF
    have hx0 : x₀ ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    choose γ w721897 w630788 using fun i : Fin (n + 1) =>
      hPR f (φ' i) hm hd (w937357 _) Ω O x₀ ρ hO hx hfx
    have w528902 : γ ≠ 0 := by
      intro h0
      have h1 := w630788 (Fin.cast hn i₀)
      have h2 : φ' (Fin.cast hn i₀) = C X := by
        simp only [φ']
        rw [← hi₀]
        rfl
      rw [h2, aevalAeval_X, div_self hx0, h0, Pi.zero_apply, sub_zero, map_one] at h1
      exact lt_irrefl _ h1
    have w333658 := hc₃ Ω γ w528902 w721897
    set z := ∑ i, algebraMap E Ω (c i) * γ i with hz
    have w332046 : z ∈ algebraicClosure E Ω := sum_mem fun i _ =>
      mul_mem (IntermediateField.algebraMap_mem _ _)
        ((mem_algebraicClosure_iff (F := E)).2 ((w721897 i).tower_top (L := E)))
    have w490566 : z ∈ O := w630803 O hO ((mem_algebraicClosure_iff).1 w332046)
    have w080266 : z⁻¹ ∈ O := w630803 O hO ((mem_algebraicClosure_iff).1 (inv_mem w332046))
    have w525928 : O.valuation z = 1 :=
      (O.valuation_eq_one_iff ⟨z, w490566⟩).1
        (IsUnit.of_mul_eq_one ⟨z⁻¹, w080266⟩ (Subtype.ext (mul_inv_cancel₀ w333658)))
    have hsplit : aevalAeval x₀ ρ Φ / x₀ = z + ∑ i, algebraMap E Ω (c i) *
        (aevalAeval x₀ ρ (φ' i) / x₀ - γ i) := by
      simp only [Φ, map_sum, map_mul, aevalAeval_C, aeval_C, hQ, Finset.sum_div, hz,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hw : O.valuation (∑ i, algebraMap E Ω (c i) * (aevalAeval x₀ ρ (φ' i) / x₀ - γ i)) < 1 :=
      O.valuation.map_sum_lt one_ne_zero fun i _ => by
        rw [map_mul]
        exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).2 (hO _)) (w630788 i)
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (w525928 ▸ hw), w525928]
  have hrank : Module.finrank E (E[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 :=
    (hQR E F Φ w115941 hunit).trans w591794
  obtain ⟨x', y', hxy, w713276⟩ := hLP E F Φ (ι (C X)) (τ (ι X)) n hF0 w197245 w472461 hrank
  rw [hη] at w713276
  refine w183413 f ?_ w713276
  rw [← sub_eq_zero]
  simpa [F, evalEval_C] using hxy

end w439130.v648205.w308999
