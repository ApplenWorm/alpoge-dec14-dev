import P.M10354
import P.M17263
import P.M86727

noncomputable section
namespace w439130.w285463.w733139
open w705092 Module NumberField w494574.v383891 w285463.v296206 w415987
open LaurentSeries (derivative)
open scoped LaurentSeries

private theorem w453456 {F : Type} [Field F] [NumberField F] {g n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h c : ℝ} (hh : w061031 g χ h) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hinf : ∀ (E : Type) [Field E] [Algebra F E] (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E),
      w405005 g χ (InfinitePlace.mk σ).1 ι μ →
        ‖σ (μ ^ m * algebraMap F E (a (InfinitePlace.mk (σ.comp (algebraMap F E)))))‖ ≤ c)
    (hfin : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (v : FinitePlace F) (w : FinitePlace E)
      (ι : A →ₐ[F] E⸨X⸩) (μ : E), (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → w405005 g χ w.1 ι μ →
        w (μ ^ m * algebraMap F E (a' v)) ≤ 1)
    (w707120 : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤
      m * h + finrank ℚ F * Real.log c := by
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, w760883, hsum⟩ := hh
  obtain ⟨w752375, r, hr, w496692⟩ := w738162.w254182 F E
  have hI : ∀ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤ w.mult * (Real.log c - m * Real.log (w (μ w))) := by
    intro w
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨ι, hι⟩ := hμ w
    have hσ : InfinitePlace.mk (w.embedding.comp (algebraMap F E)) = w.comap (algebraMap F E) := by
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    have hdisc : w405005 g χ (InfinitePlace.mk w.embedding).1 ι (μ w) := by rwa [InfinitePlace.mk_embedding]
    have hb := hinf E w.embedding ι (μ w) hdisc
    rw [hσ, map_mul, map_pow, norm_mul, norm_pow, InfinitePlace.norm_embedding_eq,
      InfinitePlace.norm_embedding_eq] at hb
    have h1 : 0 < w (μ w) := InfinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a (w.comap (algebraMap F E)))) :=
      InfinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha _))
    have hl := Real.log_le_log (by positivity) hb
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow] at hl
    rw [InfinitePlace.comap_apply]
    linarith
  have hF : ∀ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤ -(m * Real.log (w (ν w))) := by
    intro w
    obtain ⟨ι, hι⟩ := hν w
    have hb := hfin E (r w) w ι (ν w) (fun x => hr w x) hι
    have h1 : 0 < w (ν w) := FinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a' (r w))) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha' _))
    have hb' : w (ν w) ^ m * w (algebraMap F E (a' (r w))) ≤ 1 := by
      simpa only [show ∀ x : E, w x = w.1 x from fun _ => rfl, map_mul, map_pow] using hb
    have hl := Real.log_le_log (by positivity) hb'
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow, Real.log_one] at hl
    linarith
  obtain ⟨hfinite, hfeq⟩ := w496692 a' w707120
  have hsupp : ∀ {ι : Type} (f : ι → ℝ) (s : Set ι), s.Finite → (∀ i ∉ s, f i = 0) →
      Function.HasFiniteSupport f := fun f s hs hf =>
    hs.subset (Function.support_subset_iff'.2 hf)
  have w644671 : ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤
      -(m * ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) := by
    rw [mul_finsum, ← finsum_neg_distrib]
    refine finsum_le_finsum (hsupp _ _ hfinite fun w hw => ?_) (hsupp _ _ w760883 fun w hw => ?_) hF
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
  have w697143 : ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤
      Real.log c * finrank ℚ E - m * ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) := by
    refine (Finset.sum_le_sum fun w _ => hI w).trans_eq ?_
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have w624264 := w752375 fun v => Real.log (v (a v))
  have w795580 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E, Nat.cast_mul]
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
  have w371883 : (m : ℝ) * -(∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ m * (finrank F E * h) :=
    mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)
  rw [w795580] at w697143
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

theorem w726779 : w997902 → w931699 → w679601 → w206388 → w871206 → w666698 := by
  intro hK hE w147088 w572634 w739387 g n hg m M N hm
  have hG := hK.tow037467
  obtain ⟨c, -, hc⟩ := w739387 g m M N hg
  refine ⟨Real.log c, fun F₀ F _ _ _ _ _ P σ h hgen hh => ?_⟩
  obtain ⟨j₀, hj⟩ := (hG.w532696 F₀ P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.w307904 F₀ P j₀ hj
  have := w494574.v211053.w598478 hG.cells F₀ _ _ I hA h0
  obtain ⟨i, j, L, χ, -, hχ, hk⟩ := w064620 hG hE σ hj hI
  have w328243 : w738162.w060579 g (w801563 j) := by
    rw [L.ring, ← hgen]
    exact (w652370.w023574 hG.cells w738162.w254182 F₀ F _ 0 _ Fin.elim0 hA.2).1
  have w921824 := w686667 w738162.w254182 L.ring hA.2.1 hk (hh.2 j₀ I (hgen ▸ hg) hj hI)
  rw [hgen] at w921824
  have w161629 : w567539 := w652370.w543430 (w738162.w540423 w541206.v476208.v205952) w738162.w878526
    w652370.w949876 w652370.clear
  rw [σ.divisor]
  have w653367 : w199692 F σ.C.field := (hG.words' F σ.C).1
  obtain ⟨-, e, w681963⟩ := hG.w878208 F σ.C
  have he : ∀ x, (e x).1.toSubring = w461946 x := fun x => (w681963 x).1
  have hPx := hG.w720255 F σ.C σ.x j L.above
  let Q : Fin n → ValuationSubring σ.C.field := fun i => (e (σ.y i).v903378).1
  have hPc : ∀ i, Over F (Q i) ∧ ∀ f (c : w801563 j), j f = c.1 →
      (Q i).valuation (f - algebraMap F σ.C.field (χ i c)) < 1 := fun i =>
    ⟨(e (σ.y i).v903378).2, fun f c hf => w416687 e he _ (hχ i f c hf)⟩
  have w618899 := w167830 e he (fun i => (σ.y i).v903378) m
  intro t s a s' a' ht hs hs' hfin
  have w038255 := (hPx.1 t).1 ht
  obtain ⟨hw0, hw, hwc, hc0⟩ := w359469 (F := F) w038255 m
  have w654578 : Transcendental F t := by
    intro halg
    obtain ⟨b, rfl⟩ := w653367.2 t halg
    have := w328243.1 _ ((w801563 j).algebraMap_mem b)
    rw [AlgHom.commutes] at w038255
    omega
  have w117491 := w572634 F σ.C.field w653367 j t m ⟨t, w038255⟩ w654578 hm n χ Q hPc
  have w973422 := w147088 F σ.C.field w653367 j t m ⟨t, w038255⟩ w654578 hm
  have key : ∀ (g : σ.C.field) (b : F), w593040 σ.x.v903378 (g - algebraMap F _ b) →
      (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
    intro g b w573381
    obtain ⟨h1, h2⟩ := (hPx.2 g b).1 w573381
    rw [(v593939 hw0 hw h1).2, hwc, h2]
  have hle := w453456 (m := m) (c := c) w921824 (fun v => a v * (j t).coeff 1 ^ m) (fun v => a' v * (j t).coeff 1 ^ m)
    (fun v => mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc0)) (fun v => mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc0))
    (fun E _ _ ρ ι μ hd => by
      rw [← key _ _ (hs _).1.2.1]
      exact hc F _ w653367 E j n χ ρ ι μ _ t w038255 w328243 hd ((w117491 _).2 ⟨_, rfl, (w618899 _).1 (hs _).1.1⟩) ((hs _).2 _ rfl))
    (fun E _ _ _ v w ι μ hvw hd => by
      rw [← key _ _ (hs' v).1.2.1]
      exact w161629 F E g n m _ χ v.1 w ι μ _ hg hm w328243 hvw hd ((w117491 _).2 ⟨_, rfl, (w618899 _).1 (hs' v).1.1⟩)
        ((w973422 v.1 (s' v)).2 (hs' v).2))
    ((w179618 hc0 m a').2 hfin)
  rw [w900144 hc0 m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle
  refine hle.trans_eq ?_
  rw [← Module.finrank_mul_finrank ℚ F₀ F, Nat.cast_mul]
  ring

end w439130.w285463.w733139
