import P.M20782

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace w675311.w638817

theorem v113546 {E A V : Type} [CommRing E] [CommRing A] [Algebra E A] [AddCommGroup V] [Module A V] [Module E V]
    {M : ℕ} (D : Derivation E A V) (x : Fin M → A) (f : MvPolynomial (Fin M) E) :
    D (aeval x f) = ∑ i, aeval x (pderiv i f) • D (x i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, add_smul, Finset.sum_add_distrib,
      Finset.smul_sum, mul_smul]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [pderiv_X_of_ne hi.symm]
    · simp

theorem v563462 {E k : Type} [CommRing E] [CommRing k] {M m : ℕ} (φ : E →+* k) (c : k) (x : Fin M → k)
    {f : MvPolynomial (Fin M) E} (hf : f.IsHomogeneous m) : eval₂ φ (c • x) f = c ^ m * eval₂ φ x f := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i, d i = m := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring

theorem w475112 {E : Type} [CommRing E] {M : ℕ} (b : Fin M) (f : MvPolynomial (Fin M) E) :
    ∃ (m : ℕ) (F h : MvPolynomial (Fin M) E), F.IsHomogeneous m ∧ f = F + (X b - 1) * h := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, 0, isHomogeneous_C _ _, by simp⟩
  | add p q hp hq =>
    obtain ⟨m, F, h, hF, rfl⟩ := hp
    obtain ⟨m', F', h', hF', rfl⟩ := hq
    obtain ⟨u, hu⟩ := sub_one_dvd_pow_sub_one (X b : MvPolynomial (Fin M) E) m
    obtain ⟨u', hu'⟩ := sub_one_dvd_pow_sub_one (X b : MvPolynomial (Fin M) E) m'
    refine ⟨m + m', F * X b ^ m' + X b ^ m * F', h + h' - F * u' - u * F',
      (hF.mul (isHomogeneous_X_pow b m')).add ((isHomogeneous_X_pow b m).mul hF'), ?_⟩
    linear_combination (-F) * hu' - F' * hu
  | mul_X p j hp =>
    obtain ⟨m, F, h, hF, rfl⟩ := hp
    exact ⟨m + 1, F * X j, h * X j, hF.mul (isHomogeneous_X _ j), by ring⟩

def v075571 {E k : Type} [CommRing E] [Field k] {M : ℕ} (Q : MvPolynomial (Fin M) E → Prop)
    (θ : MvPolynomial (Fin M) E →+* k) : Submodule k (Fin M → k) where
  carrier := {w | ∀ f, Q f → ∑ i, θ (pderiv i f) * w i = 0}
  add_mem' := fun {u v} hu w573381 f hf => by simp [mul_add, Finset.sum_add_distrib, hu f hf, w573381 f hf]
  zero_mem' := fun f _ => by simp
  smul_mem' := fun c u hu f hf => by
    have := congrArg (c * ·) (hu f hf)
    simp only [Finset.mul_sum, mul_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem w142093 {E k : Type} [CommRing E] [Field k] {M : ℕ} {Q : MvPolynomial (Fin M) E → Prop}
    {θ : MvPolynomial (Fin M) E →+* k} {w : Fin M → k} :
    w ∈ v075571 Q θ ↔ ∀ f, Q f → ∑ i, θ (pderiv i f) * w i = 0 := Iff.rfl

theorem split {E B : Type} [CommRing E] [CommRing B] [Algebra E B] [Algebra.FormallySmooth E B] {M : ℕ}
    (π : MvPolynomial (Fin M) E →ₐ[E] B) (hπ : Function.Surjective π) :
    ∃ p : Fin M → MvPolynomial (Fin M) E, (∀ i, π (p i) = π (X i)) ∧
      ∀ f, π f = 0 → ∀ j, π (pderiv j (aeval p f)) = 0 := by
  obtain ⟨g, hg⟩ := (Algebra.FormallySmooth.iff_split_surjection π hπ).1 inferInstance
  choose p hp using fun i => Ideal.Quotient.mk_surjective (g (π (X i)))
  refine ⟨p, fun i => ?_, fun f hf j => ?_⟩
  · have h := AlgHom.congr_fun hg (π (X i))
    rw [AlgHom.comp_apply, ← hp] at h
    exact h
  · have h : (Ideal.Quotient.mkₐ E (RingHom.ker π.toRingHom ^ 2)).comp (aeval p) = g.comp π := by
      refine algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
      exact hp i
    have h2 := AlgHom.congr_fun h f
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hf, map_zero, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      pow_two] at h2
    refine Submodule.mul_induction_on (C := fun u => π (pderiv j u) = 0) h2 (fun u hu v w573381 => ?_) fun u v hu w573381 => ?_
    · have hu' : π u = 0 := hu
      have hv' : π v = 0 := w573381
      simp [hu', hv']
    · simp [hu, w573381]

theorem trace {E B : Type} [CommRing E] [CommRing B] [Algebra E B] [Algebra.FormallySmooth E B] {M : ℕ}
    (π : MvPolynomial (Fin M) E →ₐ[E] B) (hπ : Function.Surjective π) :
    ∃ t : MvPolynomial (Fin M) E, ∀ (k : Type) [Field k] (θ : MvPolynomial (Fin M) E →+* k),
      (∀ f, π f = 0 → θ f = 0) → θ t = Module.finrank k (v075571 (fun f => π f = 0) θ) := by
  classical
  obtain ⟨p, hp, hq⟩ := split π hπ
  refine ⟨∑ i, pderiv i (p i), fun k _ θ hθ => ?_⟩
  have ha : ∀ f, θ (aeval p f) = θ f := fun f => by
    have h : π.comp (aeval p) = π := by
      ext i
      simpa using hp i
    have := hθ (aeval p f - f) (by rw [map_sub, ← AlgHom.comp_apply, h, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  have h : LinearMap.IsProj (v075571 (fun f => π f = 0) θ) (Matrix.toLin' (Matrix.of fun i j => θ (pderiv j (p i)))) := by
    refine ⟨fun w f hf => ?_, fun w hw => funext fun i => ?_⟩
    · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 := hθ _ (hq f hf j)
      rw [v113546, map_sum] at h1
      simp only [smul_eq_mul, map_mul, ha] at h1
      simp only [← mul_assoc, ← Finset.sum_mul, h1, zero_mul]
    · have h1 := hw (p i - X i) (by simp [hp])
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h1
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, h1]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [pderiv_X_of_ne hj.symm]
      · simp
  rw [← h.trace, Matrix.trace_toLin'_eq, map_sum]
  rfl

theorem w264436 {E L ι : Type} [CommRing E] [CommRing L] [Algebra E L] [Fintype ι] (c : ι → L) (δ : ι → Derivation E L L)
    (u : L) : (∑ a, c a • δ a) u = ∑ a, c a * δ a u := by
  simp

theorem w630204 (w015032 : w341306.w752521) (de : w723644) {E L : Type} [Field E] [CharZero E] [Field L] [Algebra E L] {M n : ℕ}
    (y : Fin M → L) (hn : Algebra.trdeg E L = n) (hy : IntermediateField.adjoin E (Set.range y) = ⊤) :
    Module.finrank L (v075571 (fun f : MvPolynomial (Fin M) E => aeval y f = 0) (aeval y : _ →ₐ[E] L).toRingHom) = n := by
  obtain ⟨ι, τ₀, h₀⟩ := exists_isTranscendenceBasis' E L
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (h₀.cardinalMk_eq_trdeg.trans hn)
  have hτ : IsTranscendenceBasis E (τ₀ ∘ e.symm) := (isTranscendenceBasis_equiv e.symm).2 h₀
  obtain ⟨d1, d2, d3⟩ := w015032 E L
  obtain ⟨δ, hδ⟩ := d2 n _ hτ.1
  have hl : LinearIndependent L fun a i => δ a (y i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have h := (d1 (Set.range y) ((τ₀ ∘ e.symm) b)).1
      (isAlgebraic_algebraMap (⟨(τ₀ ∘ e.symm) b, by rw [hy]; trivial⟩ : IntermediateField.adjoin E (Set.range y)))
      (∑ a, c a • δ a) (by
        rintro _ ⟨i, rfl⟩
        simpa [w264436] using congrFun hc i)
    simp only [w264436, hδ] at h
    simpa using h
  have hs : Submodule.span L (Set.range fun a i => δ a (y i)) =
      v075571 (fun f : MvPolynomial (Fin M) E => aeval y f = 0) (aeval y : _ →ₐ[E] L).toRingHom := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun w hw => ?_
    · rintro _ ⟨a, rfl⟩ f hf
      have h := v113546 (δ a) y f
      rw [show aeval y f = 0 from hf, map_zero] at h
      exact h.symm
    · obtain ⟨D, hD⟩ := de M E L y w hy hw
      refine (Submodule.mem_span_range_iff_exists_fun L).2 ⟨fun a => D ((τ₀ ∘ e.symm) a), funext fun i => ?_⟩
      have h := (d3 L).2 n _ δ hτ hδ D (y i)
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hD] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, mul_comm]
  rw [← hs, finrank_span_eq_card hl, Fintype.card_fin]

theorem v449027 (w015032 : w341306.w752521) (de : w723644) {E L : Type} [Field E] [CharZero E] [Field L] [Algebra E L] {M n : ℕ}
    (y : Fin M → L) (hn : Algebra.trdeg E L = n) (hf : IsFractionRing (Algebra.adjoin E (Set.range y)) L)
    (hs : Algebra.Smooth E (Algebra.adjoin E (Set.range y))) (k : Type) [Field k] (θ : MvPolynomial (Fin M) E →+* k)
    (hθ : ∀ f, aeval y f = 0 → θ f = 0) :
    Module.finrank k (v075571 (fun f : MvPolynomial (Fin M) E => aeval y f = 0) θ) = n := by
  have hy : IntermediateField.adjoin E (Set.range y) = ⊤ := by
    refine eq_top_iff.2 fun u _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Algebra.adjoin E (Set.range y)) u
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin E _ a.2) (IntermediateField.algebra_adjoin_le_adjoin E _ b.2)
  let π : MvPolynomial (Fin M) E →ₐ[E] Algebra.adjoin E (Set.range y) :=
    (aeval y).codRestrict _ fun f => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨f, rfl⟩
  have hπ : Function.Surjective π := fun u => by
    obtain ⟨f, h⟩ := (Algebra.adjoin_range_eq_range_aeval E y).le u.2
    exact ⟨f, Subtype.ext h⟩
  have he : (fun f => π f = 0) = fun f : MvPolynomial (Fin M) E => aeval y f = 0 :=
    funext fun f => propext Subtype.ext_iff
  obtain ⟨t, ht⟩ := trace π hπ
  have h1 := ht L (aeval y : _ →ₐ[E] L).toRingHom fun f h => (congrFun he f).mp h
  have h2 := ht k θ fun f h => hθ f ((congrFun he f).mp h)
  rw [he] at h1 h2
  rw [w630204 w015032 de y hn hy] at h1
  have h3 := hθ (t - n) (by rw [map_sub, map_natCast, sub_eq_zero]; exact h1)
  rw [map_sub, map_natCast, sub_eq_zero, h2] at h3
  have : CharZero k := (RingHom.charZero_iff (θ.comp C).injective).1 inferInstance
  exact Nat.cast_injective h3

theorem v761929 {E L : Type} [Field E] [Field L] [Algebra E L] {M n : ℕ}
    (z : Fin M → L) (b : Fin M) (hb : z b ≠ 0) (k : Type) [Field k] (φ : E →+* k) (x : Fin M → k) (hx : x b ≠ 0)
    (h0 : ∀ (f : MvPolynomial (Fin M) E) m, f.IsHomogeneous m → aeval z f = 0 → eval₂ φ x f = 0)
    (hn : (∀ f, aeval (fun i => z i / z b) f = 0 → eval₂Hom φ ((x b)⁻¹ • x) f = 0) → Module.finrank k
      (v075571 (fun f : MvPolynomial (Fin M) E => aeval (fun i => z i / z b) f = 0) (eval₂Hom φ ((x b)⁻¹ • x))) = n) :
    ∃ w : Fin (n + 1) → Fin M → k, LinearIndependent k w ∧ Submodule.span k (Set.range w) =
      v075571 (fun f : MvPolynomial (Fin M) E => (∃ m, f.IsHomogeneous m) ∧ aeval z f = 0) (eval₂Hom φ x) := by
  classical
  set y : Fin M → L := fun i => z i / z b with hy
  have hyz : ∀ (f : MvPolynomial (Fin M) E) m, f.IsHomogeneous m → (aeval y f = 0 ↔ aeval z f = 0) := fun f m h => by
    have : y = (z b)⁻¹ • z := funext fun i => by simp [hy, div_eq_inv_mul]
    rw [this, aeval_def, aeval_def, v563462 _ _ _ h]
    simp [hb]
  have hyb : y b = 1 := div_self hb
  set x' : Fin M → k := (x b)⁻¹ • x with hx'
  have hxb : x' b = 1 := by simp [hx', hx]
  have hd : ∀ (f : MvPolynomial (Fin M) E) m, f.IsHomogeneous m → ∀ w : Fin M → k,
      (∑ i, eval₂Hom φ x' (pderiv i f) * w i = 0 ↔ ∑ i, eval₂Hom φ x (pderiv i f) * w i = 0) := fun f m h w => by
    simp only [coe_eval₂Hom, hx', v563462 φ _ x h.pderiv, mul_assoc, ← Finset.mul_sum]
    simp [hx]
  have hθ : ∀ f, aeval y f = 0 → eval₂Hom φ x' f = 0 := fun f h => by
    obtain ⟨m, F, g, hF, rfl⟩ := w475112 b f
    have h1 : aeval y F = 0 := by simpa [hyb] using h
    have h2 := h0 F m hF ((hyz F m hF).1 h1)
    have h3 : eval₂Hom φ x' F = 0 := by rw [coe_eval₂Hom, hx', v563462 φ _ x hF, h2, mul_zero]
    rw [map_add, map_mul, map_sub, map_one, eval₂Hom_X', hxb, h3]
    ring
  have hX : ∀ w : Fin M → k, ∑ i, eval₂Hom φ x' (pderiv i (X b - 1 : MvPolynomial (Fin M) E)) * w i = w b := fun w => by
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [pderiv_X_of_ne hj.symm]
    · simp
  have hr := hn hθ
  set T := v075571 (fun f : MvPolynomial (Fin M) E => aeval y f = 0) (eval₂Hom φ x') with hT
  set T' := v075571 (fun f : MvPolynomial (Fin M) E => (∃ m, f.IsHomogeneous m) ∧ aeval z f = 0) (eval₂Hom φ x) with hT'
  have key : ∀ w, w ∈ T ↔ w ∈ T' ∧ w b = 0 := fun w => by
    refine ⟨fun h => ⟨fun f ⟨⟨m, hm⟩, h1⟩ => (hd f m hm w).1 (h f ((hyz f m hm).2 h1)), ?_⟩, fun ⟨h, hw⟩ f h1 => ?_⟩
    · rw [← hX w]
      exact h _ (by simp [hyb])
    · obtain ⟨m, F, g, hF, rfl⟩ := w475112 b f
      have h2 : aeval y F = 0 := by simpa [hyb] using h1
      have h3 := (hd F m hF w).2 (h F ⟨⟨m, hF⟩, (hyz F m hF).1 h2⟩)
      have h4 : eval₂Hom φ x' (X b - 1 : MvPolynomial (Fin M) E) = 0 := by
        rw [map_sub, map_one, eval₂Hom_X', hxb, sub_self]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul, h4, zero_mul, zero_add, add_mul,
        Finset.sum_add_distrib, h3, mul_assoc, ← Finset.mul_sum, hX, hw, mul_zero]
  have w254762 : x ∈ T' := fun f ⟨⟨m, hm⟩, h1⟩ => by
    have h2 := congrArg (eval₂Hom φ x) hm.sum_X_mul_pderiv
    rw [map_nsmul, show eval₂Hom φ x f = 0 from h0 f m hm h1, smul_zero, map_sum] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval₂Hom_X', mul_comm]
  let β := Module.finBasisOfFinrankEq k T hr
  have hβ : Submodule.span k (Set.range fun a => (β a : Fin M → k)) = T := by
    have := congrArg (Submodule.map T.subtype) β.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
  refine ⟨Fin.cons x fun a => (β a : Fin M → k), ?_, ?_⟩
  · rw [linearIndependent_finCons, hβ]
    exact ⟨β.linearIndependent.map' T.subtype T.ker_subtype, fun h => hx ((key x).1 h).2⟩
  · rw [Fin.range_cons, Submodule.span_insert, hβ]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 w254762) fun w h => ((key w).1 h).1) fun w h => ?_
    rw [show w = (w b / x b) • x + (w - (w b / x b) • x) by abel]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
      ((key _).2 ⟨T'.sub_mem h (T'.smul_mem _ w254762), ?_⟩)
    simp [hx]

theorem w382262 {E L : Type} [Field E] [Field L] [Algebra E L] {M : ℕ} (z : Fin M → L) (b : Fin M) (hb : z b ≠ 0) :
    ∃ (d q : ℕ) (G : Fin q → v288669 M E), (∀ j, (G j).IsHomogeneous d) ∧
      ∀ (f : v288669 M E) (m : ℕ), f.IsHomogeneous m → (v795985 (gen G) f ↔ aeval z f = 0) := by
  classical
  let S : Set (v288669 M E) := {f | (∃ m, f.IsHomogeneous m) ∧ aeval z f = 0}
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Ideal.span S : Ideal (v288669 M E)))
  choose m hm using fun g : s => (hs g.2).1
  let d := Finset.univ.sup m
  have hd : ∀ g, m g ≤ d := fun g => Finset.le_sup (Finset.mem_univ g)
  let e := Fintype.equivFin (s × Fin M)
  refine ⟨d, _, fun j => X (e.symm j).2 ^ (d - m (e.symm j).1) * (e.symm j).1.1, fun j => ?_, fun f n hf => ⟨fun h => ?_,
    fun h l => ⟨d, ?_⟩⟩⟩
  · have := (isHomogeneous_X_pow (e.symm j).2 (d - m (e.symm j).1)).mul (hm (e.symm j).1)
    rwa [Nat.sub_add_cancel (hd _)] at this
  · obtain ⟨u, hu⟩ := h b
    have h1 : gen (fun j => X (e.symm j).2 ^ (d - m (e.symm j).1) * (e.symm j).1.1) ≤
        RingHom.ker (aeval z : v288669 M E →ₐ[E] L) := Ideal.span_le.2 <| by
      rintro _ ⟨j, rfl⟩
      have := (hs (e.symm j).1.2).2
      simp [RingHom.mem_ker, this]
    simpa [RingHom.mem_ker, hb] using h1 hu
  · have h1 : f ∈ Submodule.span (v288669 M E) (s : Set (v288669 M E)) := he ▸ Submodule.subset_span ⟨⟨n, hf⟩, h⟩
    clear hf h
    induction h1 using Submodule.span_induction with
    | mem g hg =>
      rw [show X l ^ d * g = X l ^ m ⟨g, hg⟩ * (X l ^ (d - m ⟨g, hg⟩) * g) by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hd _)]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨e (⟨g, hg⟩, l), by simp⟩)
    | zero => simp
    | add u v _ _ hu w573381 => rw [mul_add]; exact add_mem hu w573381
    | smul a u _ hu => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hu

theorem w325691 (w537118 : w519771) (ge : w274341) {E L J : Type} [Field E] [Field L] [Algebra E L] [Fintype J] {M n d : ℕ}
    (z : Fin M → L) (b : Fin M) (hb : z b ≠ 0) (G : J → v288669 M E) (hG : ∀ j, (G j).IsHomogeneous d)
    (hS : ∀ (f : v288669 M E) (m : ℕ), f.IsHomogeneous m → (v795985 (gen G) f ↔ aeval z f = 0))
    (k : Type) [Field k] (φ : E →+* k) (x : Fin M → k) (hx : w662836 (gen G) φ x) (hxb : x b ≠ 0)
    (hn : (∀ f, aeval (fun i => z i / z b) f = 0 → eval₂Hom φ ((x b)⁻¹ • x) f = 0) → Module.finrank k
      (v075571 (fun f : MvPolynomial (Fin M) E => aeval (fun i => z i / z b) f = 0) (eval₂Hom φ ((x b)⁻¹ • x))) = n) :
    ∃ w : Fin (n + 1) → Fin M → k, w012146 (gen G) φ x w := by
  obtain ⟨s1, -, -, w886459, -⟩ := w537118 M E (gen G)
  obtain ⟨g1, -⟩ := ge M E J G
  have w137131 : ∀ j, aeval z (G j) = 0 := fun j => (hS _ d (hG j)).1 (s1 (Ideal.subset_span ⟨j, rfl⟩))
  obtain ⟨w, h1, h2⟩ := v761929 z b hb k φ x hxb (fun f m hf h => ((w886459 k φ x).1.2 hx).2 f ((hS f m hf).2 h)) hn
  refine ⟨w, h1, ?_⟩
  rw [h2]
  refine Set.ext fun v => ⟨fun h => (((g1 k φ x).2 hx).1 v).2 fun j => h _ ⟨⟨d, hG j⟩, w137131 j⟩, fun h f ⟨⟨m, hm⟩, hf⟩ => ?_⟩
  rw [← (w886459 k φ x).2 hx] at h
  exact h f ((hS f m hm).2 hf)

theorem v469795 (w537118 : w519771) (ge : w274341) (w015032 : w341306.w752521) (de : w723644) {E R J : Type} [Field E] [CharZero E]
    [Field R] [Algebra E R] [Fintype J] {M n d : ℕ} (x : Fin M → R) (l : Fin M) (hl : x l = 1) (G : J → v288669 M E)
    (hG : ∀ j, (G j).IsHomogeneous d)
    (hS : ∀ (f : v288669 M E) (m : ℕ), f.IsHomogeneous m → (v795985 (gen G) f ↔ aeval x f = 0))
    (ht : IntermediateField.adjoin E (Set.range x) = ⊤)
    (hw : w662836 (gen G) (algebraMap E R) x → ∃ w : Fin (n + 1) → Fin M → R, w012146 (gen G) (algebraMap E R) x w) :
    ∃ S : Fin n → Fin M, IsTranscendenceBasis E (x ∘ S) := by
  have hx : w662836 (gen G) (algebraMap E R) x := ((ge M E J G).1 R _ x).1.2 ⟨fun h => by simpa [hl] using congrFun h l,
    fun j => (hS _ d (hG j)).1 ((w537118 M E (gen G)).1 (Ideal.subset_span ⟨j, rfl⟩))⟩
  obtain ⟨w, hw⟩ := hw hx
  have : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range x)) R := IntermediateField.isAlgebraic_adjoin_iff_top.1
    ⟨fun u => isAlgebraic_algebraMap (⟨u, by rw [ht]; trivial⟩ : IntermediateField.adjoin E (Set.range x))⟩
  obtain ⟨t, h1, h2⟩ := exists_isTranscendenceBasis_subset (R := E) (Set.range x)
  have := ((Set.finite_range x).subset h1).fintype
  have h3 : Algebra.trdeg E R = Fintype.card t := by rw [← h2.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  obtain ⟨w', hw'⟩ := w325691 (n := Fintype.card t) w537118 ge x l (by simp [hl]) G hG hS R _ x hx (by simp [hl]) fun _ => by
    have h := w630204 w015032 de x h3 ht
    rw [show (fun i => x i / x l) = x from funext fun i => by rw [hl, div_one], hl, inv_one, one_smul]
    exact h
  have h4 : Fintype.card t = n := by
    have h5 := finrank_span_eq_card hw.1
    rw [SetLike.coe_injective (hw.2.trans hw'.2.symm), finrank_span_eq_card hw'.1] at h5
    simpa using h5
  choose S hS using fun u : t => h1 u.2
  let e := (Fintype.equivFinOfCardEq h4).symm
  refine ⟨S ∘ e, ?_⟩
  rw [show x ∘ S ∘ e = Subtype.val ∘ e from funext fun i => hS _]
  exact (isTranscendenceBasis_equiv e).2 h2

theorem v779970 (w537118 : w519771) {E : Type} [Field E] {M n d a b : ℕ} (I : Ideal (v288669 M E)) (hM : w887255 n d a b (v609327 I)) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra E R) (l : Fin M) (x : Fin M → R), x l = 1 ∧
      IntermediateField.adjoin E (Set.range x) = ⊤ ∧
      ∀ (f : v288669 M E) (m : ℕ), f.IsHomogeneous m → (v795985 I f ↔ aeval x f = 0) := by
  obtain ⟨P, hP, h1, h2⟩ := hM.integral E (RingHom.id E)
  have h3 : ∀ f, f ∈ P ↔ v795985 I f := fun f => by
    rw [h1, show (map (RingHom.id E) : v288669 M E →+* v288669 M E) = RingHom.id _ from RingHom.ext fun g => map_id g, Ideal.map_id]
    exact SetLike.ext_iff.1 (w537118 M E I).2.1 f
  obtain ⟨l⟩ : Nonempty (Fin M) := by
    by_contra h
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 ((h3 1).2 fun l => (h ⟨l⟩).elim))
  let K := FractionRing (v288669 M E ⧸ P)
  let π : v288669 M E →ₐ[E] K := (IsScalarTower.toAlgHom E (v288669 M E ⧸ P) K).comp (Ideal.Quotient.mkₐ E P)
  have hπ : ∀ f, π f = 0 ↔ f ∈ P := fun f =>
    (map_eq_zero_iff _ (IsFractionRing.injective (v288669 M E ⧸ P) K)).trans Ideal.Quotient.eq_zero_iff_mem
  have hl : π (X l) ≠ 0 := fun h => X_ne_zero l (h2 _ ((hπ _).1 h) (isHomogeneous_X _ l))
  let ξ : Fin M → K := (π (X l))⁻¹ • fun i => π (X i)
  let R := IntermediateField.adjoin E (Set.range ξ)
  let x : Fin M → R := fun i => ⟨ξ i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  refine ⟨R, inferInstance, inferInstance, l, x, Subtype.ext (inv_mul_cancel₀ hl), IntermediateField.lift_injective R ?_,
    fun f m hf => ?_⟩
  · rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  · have h4 : R.val.comp (aeval x) = aeval ξ := algHom_ext fun i => by
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      rfl
    have h5 : π = aeval fun i => π (X i) := algHom_ext fun i => by rw [aeval_X]
    rw [← h3, ← hπ, ← map_eq_zero_iff R.val R.val.injective, ← AlgHom.comp_apply, h4, aeval_def, v563462 _ _ _ hf,
      ← aeval_def, ← h5]
    exact (mul_eq_zero_iff_left (pow_ne_zero m (inv_ne_zero hl))).symm

theorem w002935 (w537118 : w519771) (ge : w274341) (w648733 : v129616) (w015032 : w341306.w752521) (de : w723644) {E L : Type} [Field E]
    [CharZero E] [Field L] [Algebra E L] {N n d q : ℕ} (z : Fin (N + 1) → L) (hn : Algebra.trdeg E L = n)
    (hz : ∀ b, z b ≠ 0 ∧ IsFractionRing (Algebra.adjoin E (Set.range fun i => z i / z b)) L ∧
      Algebra.Smooth E (Algebra.adjoin E (Set.range fun i => z i / z b))) (G : Fin q → v288669 (N + 1) E)
    (hG : ∀ j, (G j).IsHomogeneous d)
    (hS : ∀ (f : v288669 (N + 1) E) (m : ℕ), f.IsHomogeneous m → (v795985 (gen G) f ↔ aeval z f = 0)) : w128340 n d 0 0 G := by
  obtain ⟨s1, -⟩ := w537118 (N + 1) E (gen G)
  obtain ⟨g1, -, w731638, -⟩ := ge (N + 1) E (Fin q) G
  have w137131 : ∀ j, aeval z (G j) = 0 := fun j => (hS _ d (hG j)).1 (s1 (Ideal.subset_span ⟨j, rfl⟩))
  have fr : ∀ (k : Type) [Field k] (φ : E →+* k) x, w662836 (gen G) φ x →
      ∃ w : Fin (n + 1) → Fin (N + 1) → k, w012146 (gen G) φ x w := fun k _ φ x hx => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hx.1
    exact w325691 w537118 ge z b (hz b).1 G hG hS k φ x hx hb (v449027 w015032 de _ hn (hz b).2.1 (hz b).2.2 k _)
  refine ⟨hG, w648733 _ _ E _ G (fun k _ φ x hx => ?_) fun ι κ => ?_, 0, fun _ _ => 1, fun _ _ => ?_,
    fun k _ φ x h0 hx => ?_⟩
  · obtain ⟨w, hw⟩ := fr k φ x hx
    exact (((g1 k φ x).2 hx).2 n w hw).2.1
  · have hx : w662836 (gen G) (algebraMap E L) z := (g1 L _ z).1.2 ⟨fun h => (hz 0).1 (congrFun h 0), w137131⟩
    obtain ⟨w, hw⟩ := fr L _ z hx
    exact (hS _ _ (w731638 d _ hG ι κ)).2 ((((g1 L _ z).2 hx).2 n w hw).2.2 ι κ)
  · simpa using isHomogeneous_one _ _
  · obtain ⟨w, hw⟩ := fr k φ x ⟨h0, hx⟩
    exact ⟨w, 1, hw.1, hw.2, one_ne_zero, fun l S => by simp⟩

end w675311.w638817
