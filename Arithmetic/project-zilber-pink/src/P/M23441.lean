import P.M40568
import P.M26734

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 IsLocalRing MvPowerSeries
open w933418 (w940399 v159054 v083616 w289150 Over)
section
variable {n l p : ℕ} {H : w692049.w555103 n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : w427199 n A}
theorem w868890 (f : w413510 1 A) : X 0 ∣ f - C (constantCoeff f) := X_dvd_iff.2 fun m h => by
  obtain rfl : m = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp
theorem w037702 {φ₀ : A →+* A} {φ : w413510 1 A →+* w413510 1 A} (p0 : p ≠ 0) (h : w090729 p φ₀ φ) : φ₀.comp constantCoeff = constantCoeff.comp φ :=
  RingHom.ext fun f => by
    obtain ⟨g, t⟩ := w868890 f
    rw [sub_eq_iff_eq_add.1 t]; simp [h.2.2.1, h.2.2.2, p0]
theorem w347680 (h : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → Y j b = 0) : w644965 H μ (X' * Y) = w644965 H μ X' * w644965 H μ Y := by
  rw [w644965, w644965, w644965, ← det_mul]
  congr 1; ext a b
  rw [submatrix_apply, mul_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ H.wt i ⬝ᵥ μ = 1})) fun j _ => mul_eq_zero_of_right _ (h j b j.2 b.2), add_zero]
  rfl
theorem w508735 (τ : A →+* B) : w644965 H μ (G.map τ) = τ (w644965 H μ G) := (τ.map_det _).symm
theorem w811678 {Λ φ} (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : w590302 p A) (c : w697109 φ G₁ G k) (u : w102026 p H μ Λ G₁) (a : IsUnit k.det)
    (f : w925180 H μ k) (h : IsUnit (w644965 H μ G)) : IsUnit (w644965 H μ G₁) := by
  have z : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → k j b = 0 := fun j b s t => f j b (by have := abs_le.1 (w j); omega)
  have i : IsUnit (w644965 H μ k) := .of_mul_eq_one_right (w644965 H μ k⁻¹) (by
    rw [← w347680 z, nonsing_inv_mul _ a, w644965, submatrix_one _ Subtype.val_injective, det_one])
  have := (h.mul i).map (Ideal.Quotient.mk (Ideal.span {(p : A)}))
  rw [← w347680 z, c, ← w508735, Matrix.map_mul, w347680, w508735 (G := G₁)] at this
  · exact w841299 ((Ideal.span_singleton_le_iff_mem _).2 (w559729.v511422 P)) (isUnit_of_mul_isUnit_right this)
  obtain ⟨g, -, rfl⟩ := u
  intro j b s _
  rw [map_apply, w237790, diagonal_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _
    (by have := abs_le.1 (w j); omega)))
end
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p}
variable (e) in
structure w484388 : Prop extends w613442 e where
  w105050 : w300258
  w005201 : ∀ m (R : Type) [CommRing R] (a : w151962 _ m R), a.v364617 p e.H e.μ ⊤ → ∀ (A : Type) [CommRing A] m' φ₀
    (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, w090729 p φ₀ φ → IsReduced (A ⧸ Ideal.span {(p : A)}) → w664428 p e.H a φ₀ x₀ G₀ →
    w102026 p e.H e.μ ⊤ G → w231902 e.H ⊤ k₀ → w697109 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × w427199 _ _,
    w231902 e.H ⊤ z.2 ∧ w925180 e.H e.μ z.2 ∧ (∃ G₁, w664428 p e.H a φ z.1 G₁ ∧ w697109 φ G₁ G z.2) ∧
    ∃ Y, w568236 e.H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
  w348426 : ∀ (r : w682062 e.toLoc) N (𝔞 : w691908 r N), Pair p e.H e.μ ⊤ r.φ₁ N 𝔞.G 𝔞.G' 𝔞.Γ ∧ e.w696482 ⊤ 𝔞.b 𝔞.h (𝔞.G.map constantCoeff) ∧
    e.w696482 ⊤ 𝔞.b 𝔞.h' (𝔞.G'.map constantCoeff)
theorem w774923 (k : w820043 w613442) (w105050 : w300258) (w005201 : w431382) : w820043 w484388 := (k.v873474 ((w358629 w005201).v873474 (w358629 (w348426 w105050)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, w105050, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.w518100 s).2.2 1 _ _ _ _ r.w857491.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩
variable {L L' N d : ℕ} {r : w682062 e.toLoc} {𝔞 : w691908 r N} {P P' Q Q' : w300491 e}
theorem w824616 (r : w682062 e.toLoc) : e.w836620.comp constantCoeff = constantCoeff.comp r.φ₁ := w037702 v387606.ne_zero r.w857491.1
theorem w318654 (r : w682062 e.toLoc) : w043594 e (r.ι.comp C) r.φ := ⟨r.w318654.1, r.w318654.2.1, RingHom.ext fun c =>
  (DFunLike.congr_fun r.w857491.2.1 (C c)).trans (congrArg r.ι (r.w857491.1.2.2.2 c)), r.w318654.2.2.1⟩
theorem w619113 {f} (h : ¬ (p : w413510 1 e.W) ∣ f) : IsUnit (r.ι f) := by
  obtain ⟨y, i, m, t⟩ := r.w318654.2.2.1.exists_inv fun z => h (r.w318654.2.2.2 f (Ideal.mem_span_singleton.1 z))
  exact isUnit_of_mul_isUnit_right (w990750.w424399 (z := y * r.ι f) r.w318654.1.2 (by rw [← t, sub_add_cancel_left]; exact neg_mem m))
theorem w871327 {a a' : w289150 e.w 𝒞 e.s L} {x x'} (s : 𝔞.v155653 a a' x x' P Q) :
    (∃ E, a.w662836 (e.ι.comp x) P.y E) ∧ ∃ E, a'.w662836 (e.ι.comp x') Q.y E :=
  let ⟨_, _, _, _, _, _, _, _, u, v, ⟨_, E, w, _⟩, ⟨_, E', w', _⟩, _⟩ := s; ⟨⟨E, u ▸ w⟩, E', v ▸ w'⟩
namespace w484388
variable (κ : w484388 e)
include κ
theorem pS : w590302 p (w413510 1 e.W) := (κ.w105050 p 1 _ _ v387606 κ.w518100 κ.w271016).2.2.1
theorem w697152 (r : w682062 e.toLoc) : Lift p r.φ₁ := (κ.w105050 p 1 _ _ v387606 κ.w518100 κ.w271016).2.1 _ r.w857491.1
theorem w800453 (r : w682062 e.toLoc) : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun f h =>
  w486999 κ.pS fun i => w054314 r.w318654.2.2.2 r.w318654.1.1 i f (h ▸ dvd_zero _)
section
variable {a : w289150 e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : w427199 e.s.N (w413510 1 e.W)} {f : a.R →+* w413510 1 e.W}
include ha
theorem w668957 {x k₀} (w : w102026 p e.H e.μ ⊤ G) (h : w773156 a e.w836620 (G.map constantCoeff) x k₀) : ∃! z : (a.R →+* w413510 1 e.W) × w427199 _ _,
    w773156 a r.φ₁ G z.1 z.2 ∧ constantCoeff.comp z.1 = x ∧ z.2.map constantCoeff = k₀ := by
  obtain ⟨φ, l, u, v, G₀, fb, c⟩ := h
  have := (Ideal.isRadical_iff_quotient_reduced _).1 (κ.w894606 ▸ maximalIdeal.isMaximal e.W).isPrime.isRadical
  obtain ⟨z, ⟨h1, h2, h3, Y, t, s⟩, w145165⟩ := κ.w005201 _ _ _ (w990750.w219399 e ha l) _ 1 _ _ x G₀ G k₀ r.w857491.1 this fb w u c
  have i := w433939 (w179757 h1 constantCoeff)
  obtain ⟨rfl, rfl⟩ := κ.w199536 ha (κ.v592540 κ.w518100) t.1 (w102200 t) (by
    rw [← nonsing_inv_mul_cancel_left _ Y i, s]; exact w318516 (v165967 (w384863 h2 _) i) v)
  refine ⟨z, ⟨⟨φ, l, h1, h2, h3⟩, rfl, mul_one (z.2.map constantCoeff) ▸ s⟩, fun z' ⟨g, g1, g2⟩ => ?_⟩
  obtain ⟨w731638, w969539, G₁, w120277, w393090⟩ := w838122.1 g
  exact w145165 z' ⟨w731638, w969539, ⟨G₁, κ.w793426 ha κ.pS (κ.w697152 r) w120277 l, w393090⟩, 1, g1 ▸ κ.k.v122109 (w990750.w219399 e ha l) (κ.v592540 κ.w518100) _, (mul_one _).trans g2⟩
theorem w291354 {c} (h : ∀ i, a.d i c = 0) : f c = C (constantCoeff (f c)) := by
  have q : ∀ (u : e.W) (g : w413510 1 e.W) m, coeff m (rescale (fun _ => u) g) = u ^ m 0 * coeff m g := fun u g m => by
    rw [coeff_rescale, Finsupp.prod_pow, Fin.prod_univ_one]
  have := κ.w220534 ha (x := (rescale fun _ => 0).comp f) (x' := (rescale fun _ => (p : e.W)).comp f) (κ.v592540 κ.pS) (fun s => by
    choose u hu using fun m : ℕ => sub_dvd_pow_sub_pow (p : e.W) 0 m
    refine Ideal.mem_span_singleton.2 ⟨fun m => u (m 0) * coeff m (f s), MvPowerSeries.ext fun m => ?_⟩
    rw [map_sub, RingHom.comp_apply, RingHom.comp_apply, q, q, ← sub_mul, hu, ← map_natCast C, sub_zero, mul_assoc]
    exact (coeff_C_mul m (fun m => u (m 0) * coeff m (f s)) _).symm) h
  rw [← rescale_zero_apply]
  refine MvPowerSeries.ext fun m => ?_
  have := congrArg (coeff m) this
  rw [RingHom.comp_apply, RingHom.comp_apply, q, q] at this
  refine Eq.symm ((q 0 _ m).trans ?_)
  obtain z | z := eq_or_ne (m 0) 0
  · rw [z, pow_zero, one_mul]
  · rw [zero_pow z, zero_mul] at this ⊢
    exact ((κ.w518100.1.pow _).left.mul_left_eq_zero_iff.1 this.symm).symm
theorem v780494 {y E} (o : a.w662836 (e.ι.comp (constantCoeff.comp f)) y E) {A : Type} [CommRing A] {i : w413510 1 e.W →+* A} {I π z}
    (P : w544874 p I π) (m : v974137 (Ideal.span {π}) (i.comp f) z) : w682678 e a (i.comp C) z :=
  ⟨_, y, E, o, fun _ h => ⟨_, rfl, (κ.w220534 ha P m h).symm.trans (congrArg i (κ.w291354 ha h))⟩⟩
theorem w919447 (F : w773156 a r.φ₁ G f k) (h : ¬ (p : w413510 1 e.W) ∣ w644965 e.H e.μ G) :
    ∃ G₁, w394300 e a r.φ (r.ι.comp f) G₁ ∧ IsUnit (w644965 e.H e.μ G₁) :=
  let ⟨u, v, G₁, s, t⟩ := w838122.1 (w926592 F r.ι r.w857491.2.1)
  ⟨G₁, s, w811678 (w858843 e.tow681938) r.w318654.1 t (κ.w717462 ha r.w318654.1 r.w318654.2.1 s) (w433939 u) v (w508735 r.ι ▸ w619113 h)⟩
end
variable {a a' c : w289150 e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem w183905 (s : 𝔞.v155653 a a' x x' P Q) {b b' : w289150 e.w 𝒞 e.s (3 * L')} (hb : b ∈ e.𝒜 _) (hb' : b' ∈ e.𝒜 _) {η g α η' g' α' θ}
    (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : w940399 D D d α) (h' : w940399 D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α')
    (m : P'.a ∈ w784683 D p 3) (m' : Q'.a ∈ w784683 D p 3) (u : P'.y = v159054 α P.y ∧ P'.a = w342685 p α * P.a * θ ∧ P'.E * v083616 α = P.E)
    (v : Q'.y = v159054 α' Q.y ∧ Q'.a = w342685 p α' * Q.a * θ ∧ Q'.E * v083616 α' = Q.E) : 𝔞.v155653 b b' (x.comp η) (x'.comp η') P' Q' := by
  obtain ⟨ha, ha', w717005, mQ, f, k, f', k', rfl, rfl, ⟨F, W⟩, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have w166225 := dvd_mul_right 3 L
  refine ⟨hb, hb', m, m', f.comp η, _, f'.comp η', _, rfl, rfl, ⟨κ.w212416 ha κ.pS (κ.w697152 r) hb c h o F,
    by rw [Matrix.map_mul]; exact w184875 κ.v371353 w166225 h o W u.1 u.2.2⟩, ⟨κ.w212416 ha' κ.pS (κ.w697152 r) hb' c h' o' F',
    by rw [Matrix.map_mul]; exact w184875 κ.v371353 w166225 h' o' W' v.1 v.2.2⟩, z.comp η', _, κ.w714372 ha' (κ.v592540 r.w318654.1) (t (.id _)).1 hb' o' t, ?_⟩
  have := w737122 κ.v371353 (w459576 mQ (w520097 κ.v371353 w717005)) (w459576 m' (w520097 κ.v371353 m)) c (mul_assoc 3 _ _ ▸ mul_dvd_mul_left 3 l)
    (dvd_mul_right 3 L') h h' o o' (by
      have : θ = P.a⁻¹ * w342685 p α⁻¹ * P'.a := by rw [u.2.1, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (w342685 p α), w753809 h, mul_one,
        w994853 κ.v371353 w717005.1, one_mul]
      rw [v.2.1, this, ← mul_assoc, mul_assoc _ P'.a, w282462 κ.v371353 m.1, mul_one, ← mul_assoc, mul_assoc _ _ (w342685 p α), w753809 h, mul_one,
        mul_assoc]) ψ
  convert this using 1
  have i := w137143 (g := g') (r.ι.comp f')
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (w308509 (g := g') f'), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g'.1.map z * (Y * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _)))
theorem w404108 (s : 𝔞.v155653 a a' x x' P Q) {k} (m : k ∈ w784683 D p (3 * L)) : 𝔞.v155653 a a' x x' P (Q.v475459 k) :=
  let ⟨ha, ha', w717005, mQ, f, k, f', k', h1, h2, T, T', z, Y, t, ψ⟩ := s
  ⟨ha, ha', w717005, w459576 mQ (w966360 m (dvd_mul_right 3 L)), f, k, f', k', h1, h2, T, T', z, Y, t, w572866 (w206640.2 fun q =>
    (mul_one Q.a ▸ (w238908 (a := Q.a) (norm_nonneg _)).w040872 (w206640.1 m.2.1 q).symm (norm_nonneg _) (w367226 mQ) (w367226 m)).w040872
      (w238908 (norm_nonneg _)) (norm_nonneg _) (w367226 mQ) (w396064.1 w717005.2.2 q)) ψ⟩
theorem w110705 (w292812 : w943955 (rfl : w931461 = w820043 _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.w662836 (e.ι.comp x'') Q.y E) (s : 𝔞.v155653 a a' x (x''.comp η) P Q) : 𝔞.v155653 a c x x'' P Q := by
  obtain ⟨ha, ha', w717005, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have w166225 := dvd_mul_right 3 L
  have wn := w215020 (κ.w348426 r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have w042989 := w926592 F' constantCoeff (w824616 r)
  rw [e'] at w042989 W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.w668957 (r := r) hc wn ((κ.w056275 hc κ.w518100 κ.w271016 ha' c1 w150567 o).2 w042989)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.w668957 ha' wn w042989).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.w212416 hc κ.pS (κ.w697152 r) ha' c1 w150567 o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (w308509 _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.v592540 r.w318654.1
  obtain ⟨z, m, rfl⟩ := κ.w448990 hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.w649965 hc pd m
  obtain rfl := κ.w869118 ha' pd (t (.id _)).1 (κ.w714372 hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.w919447 ha T.1 hs
  refine ⟨ha, hc, w717005, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ w120384 κ.v371353 w166225 w166225 o w W'⟩, z, Y₁, t₁,
    w292812 L cp a ha _ _ _ (w318654 r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.v780494 hc w pd m) ?_⟩
  convert ψ using 1
  have i := w137143 (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (w308509 (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end w484388
theorem w027270 (k : w820043 w484388) (w292812 : w931461) : w032172 := (k.v873474 w292812).mono fun _ ⟨κ, u⟩ _ _ _ _ _ _ _ _ _ _ s cp =>
  ⟨fun _ _ _ hb _ hb' _ _ _ _ _ _ _ _ _ => κ.w183905 s hb hb', fun _ hc _ _ _ _ o t w => κ.w110705 u cp hc o w (t ▸ s), fun _ => κ.w404108 s⟩

end w581521.w380013.X
