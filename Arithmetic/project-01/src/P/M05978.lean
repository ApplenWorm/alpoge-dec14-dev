module
public import P.M05508
public import P.M00695
public import P.M74357

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w331952
open MvPolynomial w439130.V.w618655 NumberField Height Module Matrix w808686

theorem w214325 (hC : w124369) (hK : w628571) : w331952 := by
  intro w095606 M₁ M₂ M₃ G G' hL w617340 w793207 hPos
  unfold w798252 w738352
  intro g M s T R U w926297 w692249 hR hU N hdvd τ hτ L _ _ i y a₀ hy hy1
  have hg2 : 2 ≤ g := w926297.1
  have hM : 0 < M := w926297.2.1
  have hd₁ : M₁ g N ∣ M := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₂ : M₂ g N ∣ M := (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₃ : M₃ g N ∣ M := (dvd_mul_left _ _).trans hdvd
  have w932139 := (w793207 g N hg2).2 M hM hd₂ τ hτ L i y hy
  dsimp only at w932139
  obtain ⟨E₀, w636585⟩ := Function.ne_iff.mp w932139.1
  simp only [Pi.zero_apply] at w636585
  obtain ⟨w568087, w546330⟩ := hy
  obtain ⟨-, -, ⟨f₀, hf₀⟩, w744310⟩ := T.w207695 τ hτ
  have w411111 : w593078 M τ (T.w322887 f₀) ≠ 0 := by
    intro h; apply hf₀; rw [w744310, h, mul_zero]
  have hθ : w667951 M τ ≠ 0 := by
    intro h0
    apply w411111
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have w336326 : w568087 ≠ 0 := by
    rintro rfl
    exact hθ (by rw [w546330, zero_smul])
  have w272242 : ∀ b, w568087⁻¹ * w667951 M τ b = i (y b) := by
    intro b
    rw [w546330, Pi.smul_apply, smul_eq_mul, Function.comp_apply, inv_mul_cancel_left₀ w336326]
  obtain ⟨w972207, hxI, w745357, w520233, hxW, hxD, ⟨α, hα⟩, w254762⟩ :=
    w095606 g M T τ w568087⁻¹ hτ (inv_ne_zero w336326) ⟨_, w636585⟩
  have w355302 : w972207 ∘ Sum.inl = i ∘ (y ∘ T.w693887) := by
    funext a
    simp only [Function.comp_apply, w745357, w272242]
  obtain ⟨f, hf, -, hq, w003287⟩ := w692249.w961102
  have w298841 : Ideal.span (Set.range f) ≤ T.cone.I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1)
  choose q hqm w713750 w669221 using hq
  have w403134 : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ T.cone.I := fun j => w298841 (w669221 j)
  have w679842 : Fintype.card T.cone.η ≤ s := by
    obtain ⟨τ', _, w580876, w315725, -, hι, -⟩ := w692249.sized
    rw [Fintype.card_sum, Fintype.card_sum] at hι
    omega
  let _ : Algebra L ℂ := i.toAlgebra
  have w639332 : (aeval (R := ℤ) w972207).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ T.w693887)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval w972207 (rename Sum.inl P) = i (aeval (y ∘ T.w693887) P)
    rw [aeval_rename, w104209, w355302]
  have w432456 : ∀ j, Polynomial.aeval (w972207 (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ T.w693887)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) w972207).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := hxI _ (w403134 j)
    rw [Polynomial.hom_eval₂, w639332] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => w972207 (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact w432456 j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : T.cone.η → L' := fun j => ⟨w972207 (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  let x : T.cone.θ ⊕ T.cone.η → L' := T.cone.w071940 (y ∘ T.w693887) y'
  have w167635 : i' ∘ x = w972207 := by
    funext u
    rcases u with a | j
    · exact (congrFun w355302 a).symm
    · rfl
  have w107972 : ∀ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, i' (aeval x P) = aeval w972207 P := fun P => by
    rw [w104209, w167635]
  have hii : i'.comp (algebraMap L L') = i := rfl
  have w257914 : finrank L L' ≤ (s + 1) ^ s := by
    have hL := w867151 (K := L) (fun j => w972207 (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, w432456 j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (s + 1)
      fun j _ => (w713750 j).1.trans s.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right s.succ_pos w679842
  have hfin : finrank ℚ L' = finrank ℚ L * finrank L L' := (Module.finrank_mul_finrank ℚ L L').symm
  set d := finrank ℚ L with hd
  set S := G' (s + N + d) with w677583
  have w110546 : 1 ≤ d := Module.finrank_pos
  obtain ⟨hS1, hS2, w578794⟩ := w726331 hL s N d w110546
  have w998494 : g + M ≤ s := by have := w692249.level; omega
  have w707638 : G (g + N + M) ≤ S := (hL.1.1 (by omega : g + N + M ≤ s + N)).trans hS1
  have hr0 : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have w076920 : (T.c : ℂ) ≠ 0 := by exact_mod_cast T.w444814.ne'
  have hy₁ : w046480 i' (w667951 M τ) (algebraMap L L' ∘ y) := ⟨w568087, w546330⟩
  have hxh : logHeight (x ∘ Sum.inl) = logHeight (algebraMap L L' ∘ y) :=
    logHeight_comp_equiv T.w693887 (algebraMap L L' ∘ y)
  have hyh : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := w439130.w056416.w469177 y
  have hS : (G (g + N + M) : ℝ) ≤ S := by exact_mod_cast w707638
  refine ⟨L', inferInstance, inferInstance, inferInstance, x, E₀, ?_⟩
  refine ⟨?_, fun a => rfl, hy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfin]
    calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ w257914
      _ = (s + 1) ^ s * d := Nat.mul_comm _ _
      _ ≤ S := hS2
  · obtain ⟨n, a, -, hΔ⟩ := (hU α).2
    refine ⟨fun P hP => i'.injective (by rw [w107972, map_zero]; exact hxI P hP), α, Ne.isUnit ?_⟩
    show aeval x (U α) ≠ 0
    intro h
    apply hα
    rw [hΔ, map_nsmul, ← w107972, h, map_zero, smul_zero]
  · refine ⟨fun h => ?_, f₀, fun h => ?_⟩
    · have h' := congrArg i' h
      rw [map_zero] at h'
      change i' (aeval x (T.D (Subtype.val ∘ E₀))) = 0 at h'
      rw [w107972, hxD] at h'
      exact mul_ne_zero (mul_ne_zero w076920 (pow_ne_zero _ (inv_ne_zero w336326))) w636585 h'
    · have h' := congrArg i' h
      rw [map_zero, w107972, hxW] at h'
      exact mul_ne_zero (mul_ne_zero w076920 (pow_ne_zero _ (inv_ne_zero w336326))) w411111 h'
  · intro v w573381 w961853 w286148
    have hvc : w303889.v864413 T.cone w972207 (i' ∘ v) := by
      intro P hP
      have h := congrArg i' (w573381 P hP)
      rw [map_zero, map_sum] at h
      simpa [map_mul, w107972] using h
    obtain ⟨μ, B, hB, w847921⟩ := w254762 (i' ∘ v) hvc
    have w047094 : w568087⁻¹ * w667951 M τ (T.w693887 a₀) = 1 := by
      rw [w272242, hy1, map_one]
    have hB0 : B = 0 := by
      refine hK g M s R hR τ hτ E₀ w636585 (T.w693887 a₀) w568087⁻¹ μ B (by rw [w047094]; exact one_ne_zero) hB fun e e' => ?_
      have h := congrArg i' (w286148 e e')
      rw [map_zero] at h
      unfold w303889.v137121 at h
      rw [map_sum] at h
      rw [← h]
      refine (Fintype.sum_equiv T.w693887 _ _ fun c => ?_).symm
      have w048030 := w847921 c
      simp only [Function.comp_apply] at w048030
      rw [map_mul, w107972, w048030, w745357]
      congr 1
      change aeval w972207 (aeval _ _) = _
      rw [w387885]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => exact w520233
      | some b => simp [w745357]
    intro c
    apply i'.injective
    have h0 := w847921 a₀
    have h1 := w847921 c
    simp only [Function.comp_apply, w961853, map_zero, hB0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, w745357, w047094, mul_one] at h0 h1
    have hμ : μ = 0 := by first | exact h0 | exact h0.symm | linear_combination -h0
    rw [h1, hμ, zero_mul, map_zero]
  · have hFG := (w617340 g hg2 N).2 M hM hd₁ τ hτ L L' i' y (fun fr => aeval x (T.cone.W (T.w322887.symm fr))) hy₁ ⟨(T.c * w568087⁻¹ ^ w277345 g)⁻¹, by
      funext fr
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, w107972, hxW, Equiv.apply_symm_apply]
      field_simp⟩
    have hw : logHeight (fun fr => aeval x (T.cone.W (T.w322887.symm fr))) = logHeight (fun f => aeval x (T.cone.W f)) :=
      logHeight_comp_equiv T.w322887.symm (fun f => aeval x (T.cone.W f))
    unfold w274347 at hFG
    rw [hw] at hFG
    rw [T.k₁_eq, hxh, hyh]
    push_cast at hFG ⊢
    have w815067 := logHeight_nonneg (fun f => aeval x (T.cone.W f))
    have key : finrank L L' * (((w277345 g : ℝ) - 1 / (N + 1)) * logHeight y) ≤
        logHeight (fun f => aeval x (T.cone.W f)) + finrank L L' * ((G (g + N + M) : ℝ) * d) := by
      have := mul_le_mul_of_nonneg_left hFG hr0.le
      rwa [mul_add, mul_div_cancel₀ _ hr0.ne'] at this
    have hdr : (finrank ℚ L' : ℝ) = d * finrank L L' := by rw [hfin]; push_cast; ring
    rw [hdr]
    nlinarith [mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ d * finrank L L')]
  · have w087629 := (w793207 g N hg2).2 M hM hd₂ τ hτ L' i' (algebraMap L L' ∘ y) hy₁
    dsimp only at w087629
    have h2 := w087629.2 (fun E => aeval x (T.D (Subtype.val ∘ E))) ⟨(T.c * w568087⁻¹ ^ (g + 2))⁻¹, by
      funext E
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, w107972, hxD]
      field_simp⟩
    rw [hxh]
    have w617967 : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    change _ ≤ logHeight (fun E => aeval x (T.D (Subtype.val ∘ E))) + _
    nlinarith [mul_le_mul_of_nonneg_right hS w617967]
  · intro D hD
    obtain ⟨Λ, hΛ⟩ := w352148 τ (Subtype.val ∘ E₀) w636585 (T.c * w568087⁻¹ ^ (g + 2))
      (mul_ne_zero w076920 (pow_ne_zero _ (inv_ne_zero w336326)))
    have hH : ∀ e : w246527 g M, v049955 τ e =
        (i' ∘ (w209312 T R U).v412643 x E₀ e) ᵥ* Λ := by
      intro e
      show (fun j => w970752 {j} M τ 0 e.1) = _
      rw [hΛ e.1]
      congr 1
      funext j
      simp only [Function.comp_apply]
      change _ = i' (aeval x (T.D (Subtype.val ∘ Function.update E₀ j e)))
      rw [w107972, hxD, Function.comp_update]
    have hP := (hPos g N hg2).2 M hM hd₃ τ hτ L' i' (algebraMap L L' ∘ y) hy₁ _ Λ hH D hD
    refine w559147 hP ?_
    rw [hxh]
    have w617967 : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hS w617967]
  · set ζ := aeval x T.root with hζ
    have w694545 : i' ζ = w794249 M := by rw [hζ, w107972, w520233]
    have hζ1 : ζ ^ (8 * M ^ 2) = 1 := i'.injective (by rw [map_pow, w694545, w491495 hM, map_one])
    have hb := hC L' (w935068 g M) (T.cone.θ × (w209312 T R U).E × (w209312 T R U).E × T.cone.θ)
      s (8 * M ^ 2) ζ (algebraMap L L' ∘ y) (fun q => R (T.w693887 q.1) q.2.1 q.2.2.1 (T.w693887 q.2.2.2)) (by positivity)
      hζ1 (fun q => (hR _ _ _).1 _)
    have heq : (fun q : T.cone.θ × (w209312 T R U).E × (w209312 T R U).E × T.cone.θ =>
        aeval x ((w209312 T R U).R q.1 q.2.1 q.2.2.1 q.2.2.2)) =
        fun q => aeval (fun o : Option (w935068 g M) => o.elim ζ (algebraMap L L' ∘ y))
          (R (T.w693887 q.1) q.2.1 q.2.2.1 (T.w693887 q.2.2.2)) := by
      funext q
      change aeval x (aeval _ _) = _
      rw [w387885]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => rfl
      | some b => simp [x, Cone.w071940]
    rw [heq, hxh]
    have hsS : (s : ℝ) ≤ S := by
      have : s ≤ S := le_trans (by omega : s ≤ s + N) ((hL.1.v269580 (s + N)).le.trans hS1)
      exact_mod_cast this
    have w617967 : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsS w617967]
  · have w572590 : ∀ α i, T.cone.eqn α i ∈ Set.range f := fun α => (w003287 α).1
    choose n Δ' hn w086869 w484094 w346771 w477261 using fun α => (w003287 α).2
    have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ' α := fun α => ⟨n α, by
      obtain ⟨a, ha⟩ := hn α
      intro h0
      rw [h0] at ha
      exact (pow_ne_zero a (Nat.factorial_ne_zero s)) (Nat.eq_zero_of_zero_dvd ha), w086869 α⟩
    have hfh : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.v668546 d := fun j => (hf j).2.2
    have hqs : ∀ j, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ Ideal.span (Set.range f) :=
      fun j => ⟨q j, hqm j, w669221 j⟩
    have w240261 := w089438 T f Δ' hfh hqs w572590 hΔ w346771 w477261 w692249 (fun j => (hf j).2.1) w484094
      (fun j => ⟨q j, hqm j, w713750 j, w669221 j⟩)
    have hk : w277345 g ≤ (s + 2) ^ 2 := w108204 (by omega)
    have hsz' := w888144 w240261 (N' := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d)
      ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _))
    have w237745 : finrank ℚ L' ≤ 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d := by
      rw [hfin]
      calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ w257914
        _ = (s + 1) ^ s * d := Nat.mul_comm _ _
        _ ≤ _ := Nat.le_add_left _ _
    have hadj : IntermediateField.adjoin L (Set.range y') = ⊤ := by
      apply IntermediateField.lift_injective
      have h1 : Subtype.val '' Set.range y' = Set.range fun j => w972207 (Sum.inr j) := by
        rw [← Set.range_comp]
        rfl
      rw [IntermediateField.lift_adjoin, h1]
      ext z
      rw [IntermediateField.lift, IntermediateField.mem_map]
      exact ⟨fun hz => ⟨⟨z, hz⟩, IntermediateField.mem_top, rfl⟩, fun ⟨w, _, hw⟩ => hw ▸ w.2⟩
    have hrel : ∀ P ∈ (w434246 T f Δ' hfh hqs w572590 hΔ w346771 w477261).I,
        aeval ((w434246 T f Δ' hfh hqs w572590 hΔ w346771 w477261).w071940 (y ∘ T.w693887) y') P = 0 := by
      intro P hP
      have h2 : i' (aeval x P) = 0 := (w107972 P).trans (hxI P (w298841 hP))
      exact (map_eq_zero_iff i' i'.injective).mp h2
    have hdisc := w759061 _ _ _ hsz' w237745 L L' le_rfl (y ∘ T.w693887) y' hadj hrel
    have hA := w441119 L
    have hh := logHeight_nonneg (y ∘ T.w693887)
    have w147088 : (finrank L L' : ℝ) ≤ S := by
      have : finrank L L' ≤ S := w257914.trans ((Nat.le_mul_of_pos_right _ w110546).trans hS2)
      exact_mod_cast this
    have w995398 : (w593693 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) * d ≤ S := by
      exact_mod_cast w578794
    have hF : (w593693 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) ≤ S := by
      have : w593693 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) ≤ S :=
        (Nat.le_mul_of_pos_right _ w110546).trans w578794
      exact_mod_cast this
    have e1 := mul_le_mul_of_nonneg_right w147088 hA
    have e2 := mul_le_mul_of_nonneg_right hF hh
    have w694113 : (w593693 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) *
        (logHeight (y ∘ T.w693887) + d) ≤ S * logHeight (y ∘ T.w693887) + S := by
      rw [mul_add]
      exact add_le_add e2 w995398
    calc _ ≤ _ := hdisc
      _ ≤ S * Real.log |(discr L : ℝ)| + (S * logHeight (y ∘ T.w693887) + S) := add_le_add e1 w694113
      _ = _ := by ring

end w439130.w611278.w960669.w331952

namespace w439130.w611278.w960669

public theorem w641737 : w331952 :=
  w331952.w214325 w331952.w160986 w331952.w602587

end w439130.w611278.w960669
