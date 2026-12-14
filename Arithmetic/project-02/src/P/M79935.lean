import P.M10354
import P.M41921

noncomputable section
namespace w439130.w285463.w733139
open w705092 NumberField IntermediateField
open w541206 (w371391 v804745)
open w738162 (w060579 w496447)
open w738162.v884413
open LaurentSeries (derivative)
open scoped LaurentSeries

section
variable {E : Type} [Field E]

private def w084059 (σ : E →+* ℂ) : E⸨X⸩ →+* ℂ⸨X⸩ where
  toFun f := f.map σ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' f f' := by
    ext n
    exact congrArg (fun x : ℂ⸨X⸩ => x.coeff n) (HahnSeries.map_mul (x := f) (y := f') σ.toNonUnitalRingHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma w740527 (σ : E →+* ℂ) (f : E⸨X⸩) (n : ℤ) : (w084059 σ f).coeff n = σ (f.coeff n) := rfl

private lemma w922897 (σ : E →+* ℂ) : Function.Injective (w084059 σ) := by
  intro f f' h
  ext n
  exact σ.injective (by simpa [w740527] using congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h)

private lemma w761030 (σ : E →+* ℂ) (e : E) :
    w084059 σ (algebraMap E E⸨X⸩ e) = algebraMap ℂ ℂ⸨X⸩ (σ e) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
  ext n
  by_cases h : n = 0 <;> simp [h, HahnSeries.C_apply, w740527]

private lemma w670927 {F : Type} [Field F] [Algebra F E] (c : F) :
    algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

private lemma w774893 (σ : E →+* ℂ) (f : E⸨X⸩) :
    LaurentSeries.derivative ℂ (w084059 σ f) = w084059 σ (LaurentSeries.derivative E f) := by
  ext n
  simp [LaurentSeries.derivative_apply, w740527]

private lemma w545038 (σ : E →+* ℂ) {k : ℕ} {y : E⸨X⸩} (hy : w371391 k y) : w371391 k (w084059 σ y) :=
  ⟨by simp [w740527, hy.1], fun n hn => by simp [w740527, hy.2 n hn]⟩

private lemma w805858 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) {S : Set E⸨X⸩}
    (hS : ∀ x ∈ S, w084059 σ x ∈ B) {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : w084059 σ f ∈ B := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap e => rw [w761030]; exact B.algebraMap_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact B.add_mem hx hx'
  | mul x x' _ _ hx hx' => rw [map_mul]; exact B.mul_mem hx hx'

private lemma w779079 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩)
    (w998590 : ∀ f, v804745 {a | ‖a‖ ≤ 1} f → f ∈ B)
    (w330560 : ∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B)
    {R : Subalgebra E E⸨X⸩} {k : ℕ} {y z : E⸨X⸩} (hp : w496447 R {a | ‖σ a‖ ≤ 1} k y z) {f : E⸨X⸩}
    (hf : f ∈ R) : w084059 σ f ∈ B := by
  obtain ⟨-, -, -, -, w072924, w925840, hint⟩ := hp
  have hy : w084059 σ y ∈ B := w998590 _ fun n => w072924 n
  have hz : w084059 σ z ∈ B := w998590 _ fun n => w925840 n
  have w310462 : ∀ x ∈ Algebra.adjoin E {y}, w084059 σ x ∈ B := fun x hx =>
    w805858 σ B (fun x' hx' => by rw [Set.mem_singleton_iff.mp hx']; exact hy) hx
  have w634803 : ∀ x ∈ Algebra.adjoin E {y, z}, w084059 σ x ∈ B := fun x hx =>
    w805858 σ B (by rintro _ (rfl | rfl); exacts [hy, hz]) hx
  obtain ⟨hfi, c, hc, hc0, hcf⟩ := hint f hf
  refine w330560 _ ?_ ⟨w084059 σ c, w310462 c hc,
    fun h0 => hc0 (w922897 σ (h0.trans (map_zero _).symm)), by rw [← map_mul]; exact w634803 _ hcf⟩
  exact IsIntegral.map_of_comp_eq
    (RingHom.codRestrict ((w084059 σ).comp (Algebra.adjoin E {y}).val.toRingHom) B (fun x => w310462 x.1 x.2))
    (w084059 σ) (by ext x; rfl) hfi

private lemma w402758 {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), w084059 σ f ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩)
    (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ) {x : E⸨X⸩}
    (hx : x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun a : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (a i).1))) :
    w084059 σ (x * J ^ m) ∈ B := by
  have hι : ∀ a : A, w084059 σ (ι a) ∈ B := fun a => hR _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have w513829 : J ^ m = ∏ _i : Fin m, J := by simp
    rw [w513829, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← w774893]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, map_mul]
    exact B.mul_mem (hR r r.2) hx


private lemma w978943 (σ : E →+* ℂ) (f : E⸨X⸩) : (w084059 σ f).order = f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  refine (w511546 ?_ fun m hm => ?_).1
  · rw [w740527, map_ne_zero]
    rw [← HahnSeries.leadingCoeff_eq]
    exact mt HahnSeries.leadingCoeff_eq_zero.1 hf
  · rw [w740527, HahnSeries.coeff_eq_zero_of_lt_order hm, map_zero]

end

private lemma w748228 {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    (ρ : F →+* ℂ) (Φ : F⸨X⸩ →+* ℂ⸨X⸩) (hc : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (ρ c))
    (ho : ∀ a ∈ A, (Φ a).order = a.order) {f : ℂ⸨X⸩} (hf : f ∈ Algebra.adjoin ℂ (Φ '' A)) : f.order ≤ 0 := by
  set V := Submodule.span ℂ ((fun k => Φ (w538198 A k)) '' {k | w058573 A k}) with hV
  have h1 : ∀ a ∈ A, Φ a ∈ V := by
    intro a ha
    have := w913451 hA ha
    clear ha
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul c x _ hx =>
      rw [w075639, map_mul, hc, ← w075639]
      exact V.smul_mem _ hx
  have h2 : ∀ v ∈ V, f * v ∈ V := by
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      intro v w573381
      induction w573381 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        rw [← map_mul]
        exact h1 _ (A.mul_mem ha (w222754 A k))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
      | smul c x _ hx =>
        rw [w075639, mul_left_comm, ← w075639]
        exact V.smul_mem _ hx
    | algebraMap c =>
      intro v w573381
      rw [← w075639]
      exact V.smul_mem _ w573381
    | add x y _ _ hx hy => intro v w573381; rw [add_mul]; exact V.add_mem (hx v w573381) (hy v w573381)
    | mul x y _ _ hx hy => intro v w573381; rw [mul_assoc]; exact hx _ (hy v w573381)
  have h3 : f ∈ V := by simpa using h2 _ (h1 1 A.one_mem)
  by_cases w029106 : f = 0
  · simp [w029106]
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h3
  have w713276 : l ≠ 0 := by rintro rfl; exact w029106 (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 w713276
  have hb : ∀ k ∈ l.support, Φ (w538198 A k) ≠ 0 ∧ (Φ (w538198 A k)).order = -k := fun k hk => by
    have hm := w776819 (w891697 (hl hk))
    exact ⟨(map_ne_zero Φ).2 hm.1, (ho _ (w222754 A k)).trans hm.2⟩
  rw [(w674701 _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1]
  omega

theorem w076799 : w247410 := by
  intro hG pull convergent clear w930249 g m M N hg
  obtain ⟨c, hc1, hc⟩ := w930249 (2 * g) m M N (by omega)
  refine ⟨c, hc1, ?_⟩
  intro F K _ _ _ _ w653367 E _ _ j n w715738 σ ι μ s τ hτ w473837 hdisc w920755 w123776
  have hgen := ((hG.w290286 F K).1 _).2 ⟨w653367, rfl⟩
  obtain ⟨hA, -⟩ := hG.w160900 F K _ j hgen ⟨τ, hτ⟩
  obtain ⟨-, -, hfr⟩ := hG.w658876 F K _ j hgen ⟨τ, hτ⟩
  have w573381 : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨w331450, y, a, e, w252929, w072924, ha, w798851⟩ := clear F E g n m _ w715738 (InfinitePlace.mk σ).1 ι μ _ hdisc w920755
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, w107972, w286148⟩ := pull F E g _ (InfinitePlace.mk σ).1 ι μ hg w473837 w331450
  obtain ⟨B, ev, hconv⟩ := w023814 convergent
  obtain ⟨w998590, w330560, hB⟩ := id hconv
  have w181343 : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
    ext x
    exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (w573381 x))
  rw [w181343] at w286148 w072924
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), w084059 σ f ∈ B :=
    fun f hf => w779079 σ B w998590 w330560 w286148 hf
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let Φ : F⸨X⸩ →+* ℂ⸨X⸩ := (w084059 σ).comp Ψ
  let Θ : K →+* ℂ⸨X⸩ := Φ.comp (j : K →+* F⸨X⸩)
  have hΘ : ∀ f, Θ f = w084059 σ (Ψ (j f)) := fun _ => rfl
  have w140745 : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (σ.comp (algebraMap F E) c) := by
    intro c
    have := hΨ (algebraMap F _ c)
    rw [AlgHom.commutes, w670927] at this
    change w084059 σ (Ψ (algebraMap F _ c)) = _
    rw [show Ψ (algebraMap F _ c) = _ from this, w761030]
    rfl
  have hη : Θ s * derivative ℂ (Θ τ) ^ m = w084059 σ (Ψ (j s * derivative F (j τ) ^ m) * J ^ m) := by
    rw [hΘ, hΘ, w774893, hchain]
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
  obtain ⟨w666126, w152520⟩ := w107972 m _ w920755.1
  have w965594 : Transcendental F τ := by
    intro halg
    obtain ⟨b, rfl⟩ := w653367.2 τ halg
    have := w473837.1 _ ((w801563 j).algebraMap_mem b)
    rw [AlgHom.commutes] at hτ
    omega
  have hU : ∀ {k : ℕ} {w : E⸨X⸩}, w371391 k w → v804745 {x | ‖σ x‖ ≤ 1} w → w653299 k (w084059 σ w) :=
    fun h1 h2 => ⟨w545038 σ h1, fun n => h2 n⟩
  have key := hc F K w653367 B ev (σ.comp (algebraMap F E)) Θ (w084059 σ y₀) (w084059 σ z₀) s τ hconv
    (RingHom.ext fun b => by
      change Φ (j (algebraMap F K b)) = _
      rw [AlgHom.commutes, w140745]; rfl)
    (hU w286148.2.2.1 w286148.2.2.2.2.1) (hU w286148.2.2.2.1 w286148.2.2.2.2.2.1) ?_ ?_ w965594 ?_ w123776
  · rwa [hη, w740527, w152520] at key
  · intro f hf
    refine w748228 w473837.1 _ Φ w140745 (fun a ha => ?_) (Algebra.adjoin_le ?_ hf)
    · change (w084059 σ (Ψ a)).order = _
      rw [w978943, hΨ ⟨a, ha⟩, (w331450.2.1 _).1]
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), w084059 σ w ∈ Algebra.adjoin ℂ (Φ '' w801563 j) :=
        fun w hw => w805858 σ _ (by
          rintro _ ⟨b, rfl⟩
          exact Algebra.subset_adjoin ⟨b.1, b.2, congrArg (w084059 σ) (hΨ b)⟩) hw
      rintro _ (rfl | rfl)
      exacts [h _ w286148.1, h _ w286148.2.1]
  · apply le_antisymm
    · have hyz : ∀ w ∈ Algebra.adjoin E {y₀, z₀}, w084059 σ w ∈ ℂ⟮w084059 σ y₀, w084059 σ z₀⟯ :=
        fun w hw => w805858 σ (ℂ⟮w084059 σ y₀, w084059 σ z₀⟯).toSubalgebra (by
          rintro _ (rfl | rfl)
          exacts [subset_adjoin ℂ _ (Or.inl rfl), subset_adjoin ℂ _ (Or.inr rfl)]) hw
      have hoff : ∀ f, j f ∈ w801563 j → Θ f ∈ ℂ⟮w084059 σ y₀, w084059 σ z₀⟯ := by
        intro f hf
        obtain ⟨-, d, hd, w579870, w641150⟩ := w286148.2.2.2.2.2.2 (ι ⟨_, hf⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
        have h1 := hyz _ w641150
        have h2 := hyz d (Algebra.adjoin_mono (by simp) hd)
        have h3 : Θ f = w084059 σ (d * ι ⟨_, hf⟩) / w084059 σ d := by
          rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 w579870), ← hΨ, hΘ]
        rw [h3]
        exact div_mem h1 h2
      rw [adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      obtain ⟨d, w579870, hd, w641150⟩ := hfr f
      have h3 : Θ f = Θ (d * f) / Θ d := by
        rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 w579870)]
      rw [h3]
      exact div_mem (hoff _ ((hA _).2 ⟨_, w641150, rfl⟩)) (hoff _ ((hA _).2 ⟨_, hd, rfl⟩))
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), w084059 σ w ∈ adjoin ℂ (Set.range Θ) :=
        fun w hw => w805858 σ (adjoin ℂ (Set.range Θ)).toSubalgebra (by
          rintro _ ⟨b, rfl⟩
          obtain ⟨f, -, hf⟩ := (hA b.1).1 b.2
          exact subset_adjoin ℂ _ ⟨f, by rw [hΘ, hf, hΨ]⟩) hw
      rw [adjoin_le_iff]
      rintro _ (rfl | rfl)
      exacts [h _ w286148.1, h _ w286148.2.1]
  · rw [hη]
    refine ⟨fun k hk => by rw [w740527, w666126 k hk, map_zero], w084059 σ y, n, e, fun i => σ (a i),
      hU w252929 w072924, fun i => w573381 (a i) ▸ ha i, ?_⟩
    have := w402758 σ B hderiv ι hR Ψ J hΨ hchain m (w798851 Ψ hΨ)
    simpa only [map_mul, map_pow, map_prod, map_sub, w761030, mul_assoc] using this

end w439130.w285463.w733139
