import P.M67246

noncomputable section
namespace w439130.v240138
open w563048.V Polynomial IntermediateField IsLocalRing Module w491837

theorem w660282 (h : w349764) : v219161 := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have w085608 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, w031681, w780285, w071111, -, -⟩ := h.closure K L W hW f hf
  obtain ⟨-, -, -, w216720, -, w240912, -, -⟩ := h.closure K L ⊤ (fun _ => trivial) f⁻¹ (w563048.V.w094055.w628217.mk hf).v308409.tr
  have w999551 : ∀ x ∈ w163803 (⊤ : Subring K) f⁻¹, ∃ q : K[X], w388255 f⁻¹ x q := fun x hx =>
    (w240912 x hx).imp fun _ hp => hp.1
  obtain ⟨-, -, β, p, i, hβ, hp, hunit, -⟩ := h.frame K L W hW f hf
  have hb := h.basic K L W hW
  have hfc : ∀ V ∈ w037300 W f, f ∈ V.V := fun V hV => hV.1
  have w418967 : ∀ V ∈ w037300 W f, Transcendental (ResidueField W) (V.v040221 f) := fun V hV =>
    ((hb.2.2.1 V).2.2.1 f).1 hV
  have w052239 : ∀ m, ∀ x ∈ w116281 W f m, x ∈ w163803 W.toSubring f := fun m x hx => by
    refine (w780285 x).2 ⟨(w031681 x).2 fun Q hQ => ?_, hx.2⟩
    have e := w631495 w085608 Q
    rw [max_eq_left hQ, WithZero.exp_eq_one] at e
    have := (w459524.1 hx.1) Q
    rwa [Finsupp.smul_apply, e, smul_zero, WithZero.exp_zero] at this
  have w283667 : ∀ x ∈ w163803 W.toSubring f, ∀ a, ∃ P : W[X], w388255 f (x * β a) (P.map (algebraMap W K)) :=
    fun x hx a => by
      obtain ⟨q, hq, hqW⟩ := w071111 _ (mul_mem hx (hβ a))
      obtain ⟨P, rfl⟩ := w245514 hqW
      exact ⟨P, hq⟩
  have w505685 : ∀ a a', ∃ P : W[X], P.map (algebraMap W K) = p a a' := fun a a' => by
    obtain ⟨q, hq, hqW⟩ := w071111 _ (mul_mem (hβ a) (hβ a'))
    obtain ⟨P, rfl⟩ := w245514 hqW
    exact ⟨P, w749720 f hf hq (hp a a')⟩
  choose p' hp' using w505685
  have w527694 : ∀ a a', w388255 f (β a * β a') ((p' a a').map (algebraMap W K)) := fun a a' => (hp' a a').symm ▸ hp a a'
  have w557112 : (Matrix.of p').det.map (algebraMap W K) = p.det := by
    have := RingHom.map_det (mapRingHom (algebraMap W K)) (Matrix.of p')
    rw [coe_mapRingHom] at this
    rw [this]; congr 1; exact Matrix.ext fun a a' => hp' a a'
  have hD : (Matrix.of p').det.map (residue W) ≠ 0 := by
    obtain ⟨c0, -, w665366⟩ := hunit
    intro e
    have e1 := congrArg (fun q => q.coeff i) e
    simp only [coeff_map, coeff_zero] at e1
    have e2 : (((Matrix.of p').det.coeff i : W) : K) = p.det.coeff i := by
      rw [← w557112, coeff_map]; rfl
    have hu : IsUnit ((Matrix.of p').det.coeff i) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨_, w665366⟩, Subtype.ext ?_⟩
      change ((Matrix.of p').det.coeff i : K) * (p.det.coeff i)⁻¹ = 1
      rw [e2, mul_inv_cancel₀ c0]
    exact (IsLocalRing.notMem_maximalIdeal.2 hu) ((IsLocalRing.residue_eq_zero_iff _).1 e1)
  have w794502 : ∀ a, ∃ c : ℕ, β a ∈ w169090 (c • (w269440 K f)⁻) := fun a =>
    w784334 w085608 ((w031681 _).1 ((w780285 _).1 (hβ a)).1)
  choose c hc using w794502
  set C := Finset.univ.sup c
  have hC : ∀ a, β a ∈ w169090 (C • (w269440 K f)⁻) := fun a => w916034 (fun P => by
    have h0 := (w788797 (k := K) w085608).v479103 P
    have h1 : c a ≤ C := Finset.le_sup (Finset.mem_univ a)
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) h0) (hc a)
  obtain ⟨n₀, hn₀⟩ := w582376 (C := C) (T W f β) (fun n v w573381 a => w073507 W f β hf w216720 w999551 hC w573381 a)
    (fun n => w459084 W f β w085608) (fun n v w573381 => w418638 W f β w085608 hfc w573381)
  have w502884 : ∀ n : ℕ, ∃ (r : ℕ) (e : Fin r → L),
      LinearIndependent (ResidueField W) (fun i (V : w037300 W f) => V.1.v040221 (e i)) ∧
        ∀ x, w130144 W.toSubring e x ↔ x ∈ w116281 W f n := fun n => by
    obtain ⟨e, -, -, h1, h2⟩ := h.lattice K L W hW f hf (w169090 (n • (w269440 K f)⁻)) inferInstance
    exact ⟨_, e, h1, fun x => (h2 x).trans (w314105 W f).symm⟩
  have step : ∀ n, n₀ ≤ n → w116281 W f (n + 1) ≤ w116281 W f n ⊔ (w116281 W f n).map (w587603 W f) := fun n hn => by
    obtain ⟨r, e, h1, h2⟩ := w502884 (n + 1)
    refine w613540 h2 (fun x hx => ((w314105 W f).1 hx).2) h1 fun x hx => ?_
    refine approx β w085608 hfc (fun w hw q hq w190203 V hV => ?_) (hn₀ n hn) hx (w283667 x (w052239 _ x hx))
    exact w842780 β (Matrix.of p') w527694 V (hfc V hV) (w418967 V hV) hD
      (fun a => ((w780285 _).1 (hβ a)).2 V hV) (hw V hV) q hq w190203
  obtain ⟨r, e₀, -, he₀⟩ := w502884 n₀
  refine ⟨Finset.univ.image e₀, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, -, w626790⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    rw [← w626790]
    exact w052239 n₀ _ ((he₀ (e₀ j)).1 (w771417 W e₀ j))
  · obtain ⟨m, hm⟩ := w784334 w085608 ((w031681 x).1 ((w780285 x).1 hx).1)
    refine w289273 (w116281 W f) (fun n => w783258 W f w085608) step (fun x hx => (he₀ x).2 hx) _ (fun j => ?_) m x
      ((w314105 W f).2 ⟨hm, ((w780285 x).1 hx).2⟩)
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem e₀ (Finset.mem_univ j)))

end w439130.v240138
