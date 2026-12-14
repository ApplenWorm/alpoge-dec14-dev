import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w209384

theorem const {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (w537204 : w123865)
    (hK : w285463.w199692 F K) (d : Derivation F K K) (hd : d ≠ 0) (x : K)
    (hx : d x = 0) : ∃ c : F, algebraMap F K c = x := by
  by_cases ha : IsAlgebraic F x
  · exact hK.2 x ha
  exfalso
  apply hd
  obtain ⟨hfin, -, hbij⟩ := w537204.w346957 F K hK.1
  have : FiniteDimensional F⟮x⟯ K := hfin x ha
  have : CharZero F⟮x⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective
  have : Algebra.IsSeparable F⟮x⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hs : w285463.w903725 F x := ⟨ha, inferInstance⟩
  ext y
  obtain ⟨s, hs'⟩ := (hbij x hs).2 (KaehlerDifferential.D F K y)
  have hs'' : s • KaehlerDifferential.D F K x = KaehlerDifferential.D F K y := hs'
  rw [Derivation.zero_apply]
  calc d y = d.liftKaehlerDifferential (KaehlerDifferential.D F K y) :=
        (d.liftKaehlerDifferential_comp_D y).symm
    _ = d.liftKaehlerDifferential (s • KaehlerDifferential.D F K x) := by rw [hs'']
    _ = s • d x := by rw [map_smul, d.liftKaehlerDifferential_comp_D]
    _ = 0 := by rw [hx, smul_zero]

theorem v927822 {F K : Type} [Field F] [Field K] [Algebra F K] (d : Derivation F K K)
    (hc : ∀ x, d x = 0 → ∃ c : F, algebraMap F K c = x) (S : Subring K) (θ : K) (hθ : θ ≠ 0)
    (hst : ∀ a ∈ S, d a / θ ∈ S) (hden : ∀ x : K, ∃ t ∈ S, t ≠ 0 ∧ t * x ∈ S) :
    ∀ (N : ℕ) (h : Fin N → K), LinearIndependent F h → ∃ s ∈ S, s ≠ 0 ∧
      ∀ a : Fin N → F, ∑ j, a j • h j ∈ S → ∀ j, s * algebraMap F K (a j) ∈ S := by
  intro N
  induction N with
  | zero => exact fun h _ => ⟨1, S.one_mem, one_ne_zero, fun a _ j => j.elim0⟩
  | succ N ih =>
    intro h hli
    set g := h (Fin.last N) with hg
    have hg0 : g ≠ 0 := hli.ne_zero _
    choose u hu hu0 w633118 using fun j => hden (h j)
    set T := ∏ j, u j with hT
    have hTS : T ∈ S := prod_mem (fun j _ => hu j)
    have w404670 : T ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => hu0 j)
    have w112154 : ∀ j, T * h j ∈ S := by
      intro j
      rw [hT, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm (u j), mul_assoc]
      exact S.mul_mem (prod_mem fun i _ => hu i) (w633118 j)
    let L : K →ₗ[F] K :=
      LinearMap.mulLeft F (g / θ) ∘ₗ d.toLinearMap - LinearMap.mulLeft F (d g / θ)
    have hL : ∀ y, L y = g * (d y / θ) - y * (d g / θ) := by
      intro y
      simp only [L, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        Derivation.coeFn_coe]
      ring
    have w859586 : L g = 0 := by rw [hL]; ring
    let k : Fin N → K := fun j => T ^ 2 * L (h j.castSucc)
    have hk : ∀ a : Fin N → F, ∑ j, a j • k j = T ^ 2 * L (∑ j, a j • h j.castSucc) := by
      intro a
      simp only [k, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    have w990871 : LinearIndependent F k := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [hk] at ha
      have w262360 : L (∑ j, a j • h j.castSucc) = 0 := by
        rcases mul_eq_zero.1 ha with h1 | h1
        · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h1) w404670
        · exact h1
      set y := ∑ j, a j • h j.castSucc with hy
      have hnum : g * d y - y * d g = 0 := by
        have e : g * d y - y * d g = θ * (g * (d y / θ) - y * (d g / θ)) := by
          field_simp
        rw [e, ← hL, w262360, mul_zero]
      have hdy : d (y / g) = 0 := by
        rw [Derivation.leibniz_div]
        simp only [smul_eq_mul]
        rw [hnum, mul_zero]
      obtain ⟨c, hc'⟩ := hc _ hdy
      have hyc : y = algebraMap F K c * g := by
        rw [hc']; field_simp
      have hb := (Fintype.linearIndependent_iff.1 hli)
        (Fin.lastCases (-c) a) (by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
          rw [← hy, ← hg, hyc, neg_smul, Algebra.smul_def, add_neg_cancel])
      intro j
      simpa using hb j.castSucc
    obtain ⟨s', w863487, w782775, hs'⟩ := ih k w990871
    refine ⟨s' * (T * g), S.mul_mem w863487 (w112154 _), mul_ne_zero w782775 (mul_ne_zero w404670 hg0), ?_⟩
    intro a ha
    set f := ∑ j, a j • h j with hf
    have hsplit : f = ∑ j : Fin N, a j.castSucc • h j.castSucc + a (Fin.last N) • g :=
      Fin.sum_univ_castSucc _
    have w302204 : ∑ j, (a ∘ Fin.castSucc) j • k j ∈ S := by
      rw [hk]
      have e1 : L (∑ j : Fin N, (a ∘ Fin.castSucc) j • h j.castSucc) = L f := by
        rw [hsplit, map_add, map_smul, w859586, smul_zero, add_zero]
        rfl
      rw [e1, hL]
      have key : T ^ 2 * (g * (d f / θ) - f * (d g / θ)) =
          T * (T * g) * (d f / θ) - f * (T * (d (T * g) / θ) - (T * g) * (d T / θ)) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      rw [key]
      exact sub_mem (S.mul_mem (S.mul_mem hTS (w112154 _)) (hst _ ha))
        (S.mul_mem ha (sub_mem (S.mul_mem hTS (hst _ (w112154 _))) (S.mul_mem (w112154 _) (hst _ hTS))))
    have w213212 := hs' (a ∘ Fin.castSucc) w302204
    intro j
    induction j using Fin.lastCases with
    | last =>
      have e2 : s' * (T * f) - ∑ i : Fin N, (s' * algebraMap F K (a i.castSucc)) *
          (T * h i.castSucc) = s' * (T * g) * algebraMap F K (a (Fin.last N)) := by
        rw [hsplit, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        have w694113 : ∀ i : Fin N, s' * (T * (a i.castSucc • h i.castSucc)) =
            (s' * algebraMap F K (a i.castSucc)) * (T * h i.castSucc) := fun i => by
          rw [Algebra.smul_def]; ring
        simp only [w694113]
        rw [Algebra.smul_def]
        ring
      rw [← e2]
      exact sub_mem (S.mul_mem w863487 (S.mul_mem hTS ha))
        (sum_mem fun i _ => S.mul_mem (w213212 i) (w112154 _))
    | cast i =>
      have w033666 : s' * (T * g) * algebraMap F K (a i.castSucc) =
          (s' * algebraMap F K (a i.castSucc)) * (T * g) := by ring
      rw [w033666]
      exact S.mul_mem (w213212 i) (w112154 _)

end w209384

theorem w209384 : w831906 := by
  intro w537204 hdisc F K _ _ _ _ hK O d hO hd B θ hP hW N h hli
  obtain ⟨W, w752705, w739831⟩ := hW
  have hc := w209384.const w537204 hK d hd
  have hden : ∀ x : K, ∃ t ∈ B.toSubring, t ≠ 0 ∧ t * x ∈ B.toSubring := by
    intro x
    have := hP.w348245
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors B) x
    have e : x * ((q : B) : K) = (p : K) := hpq
    refine ⟨((q : B) : K), (q : B).2, fun h0 => nonZeroDivisors.coe_ne_zero q (Subtype.ext h0), ?_⟩
    rw [mul_comm, e]
    exact p.2
  obtain ⟨s, hsB, hs0, hs⟩ :=
    w209384.v927822 d hc B.toSubring θ hP.ne hP.w050415 hden N h hli
  have : IsNoetherianRing O := by
    have := (hdisc F O hO).1
    infer_instance
  have : Algebra.FiniteType O B := hP.fin
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  obtain ⟨y, hy⟩ : ∃ y : F, y ∉ O := by
    by_contra hcon
    push Not at hcon
    exact hO (ValuationSubring.ext _ _ fun x =>
      ⟨fun _ => ValuationSubring.mem_top x, fun _ => hcon x⟩)
  have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ O.zero_mem)
  have w275887 : algebraMap F K y ≠ 0 := (map_ne_zero _).2 hy0
  have hyi : y⁻¹ ∈ O := (O.mem_or_inv_mem y).resolve_left hy
  have w398159 : ∀ r : O, ((algebraMap O B r : B) : K) = algebraMap F K (r : F) := fun r => rfl
  set w625762 : B := algebraMap O B ⟨y⁻¹, hyi⟩ with w641656
  have hxB : (w625762 : K) = algebraMap F K y⁻¹ := w398159 _
  have hI : Ideal.span {w625762} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    apply hy
    rw [← w752705 y]
    have h1 : ((u : B) : K) * (((u⁻¹ : Bˣ) : B) : K) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
    rw [hu, hxB, map_inv₀] at h1
    rw [(inv_mul_eq_one₀ (inv_ne_zero w275887 |> fun h => by simpa using h)).1 h1]
    exact w739831 ((u⁻¹ : Bˣ) : B).2
  have hK0 := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {w625762}) hI
  obtain ⟨m, hm⟩ : ∃ m, (⟨s, hsB⟩ : B) ∉ Ideal.span {w625762} ^ m := by
    by_contra hcon
    push Not at hcon
    have hmem : (⟨s, hsB⟩ : B) ∈ ⨅ i, Ideal.span {w625762} ^ i := Submodule.mem_iInf _ |>.2 hcon
    rw [hK0, Ideal.mem_bot] at hmem
    exact hs0 (congrArg Subtype.val hmem)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
  refine ⟨y⁻¹ ^ m, pow_ne_zero _ (inv_ne_zero hy0), ?_⟩
  intro a ha j
  by_contra hj
  have hinv : (y⁻¹ ^ m * a j)⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left hj
  have w768205 : a j ≠ 0 := by
    rintro h0
    apply hj
    rw [h0, mul_zero]
    exact O.zero_mem
  have w046815 : algebraMap F K (a j) ≠ 0 := (map_ne_zero _).2 w768205
  apply hm
  refine ⟨⟨s * algebraMap F K (a j), hs a ha j⟩ * algebraMap O B ⟨_, hinv⟩, ?_⟩
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hxB, w398159]
  simp only [map_inv₀, map_mul, map_pow]
  field_simp

end w439130.w893729.Scheme
