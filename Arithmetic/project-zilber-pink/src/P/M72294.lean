import P.M79296
import P.M52827

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open w692049 (w793557 v080436 Eqv w277309 w962158 w269440)
variable {D : w063846} {C : D.v410370} {p : ℕ} [hp : Fact p.Prime] {e : w579524 D C p}
theorem w892388 {k : w427199 D.n (w119390 p)} (h : k ∈ w784683 D p 3) : k ∈ e.w611110 := ⟨1, 1, k, h, w150567, by rw [w410623, Matrix.one_mul],
  fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [w933418.v083616, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
omit hp in
theorem w367226 {k : w427199 D.n (w119390 p)} (h : k ∈ w784683 D p 3) (q : w661628 p) : w153377 q 1 k ∧ w153377 q 1 k⁻¹ :=
  ⟨(w206640.1 h.2.1 q).w471698 (w968726 q 3) w701782, by simpa using w206640.1 h.2.2 q⟩
theorem w380440 {n j : ℕ} {β : w427199 n ℚ} (h : ∀ i i', (((p ^ j : ℕ) : ℚ) * β i i').den = 1) (q : w661628 p) : w153377 q 1 (w342685 p β) := fun i i' => by
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (Rat.coe_int_num_of_den_eq_one (h i i'))
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, Nat.cast_pow, Rat.cast_pow, norm_mul, norm_pow, w951349 hp.out q,
    one_pow, one_mul] at this
  exact this.ge.trans (IsUltrametricDist.norm_intCast_le_one _ _)
omit hp in
theorem w739145 {N : ℕ} {θ : w427199 D.n ℚ} (h : w933418.w940399 D D N θ) : w962158 N θ := by
  obtain ⟨h0, -, β, -, h1, -, h2⟩ := h
  refine ⟨h0, right_ne_zero_of_mul (a := β.det) (by rw [← det_mul, h1, det_one]; exact one_ne_zero),
    .of fun i j => (N * θ i j).num, .of fun i j => (N * β i j).num,
    Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 i j).1, ?_⟩
  rw [inv_eq_left_inv h1]
  exact Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 j i).2
omit hp in
theorem w472612 {c k : ℕ} (hk : 0 < k) : w269440 c p * k ∣ w269440 (c * k) p := by
  have h : c ≤ c * k := Nat.le_mul_of_pos_right c hk
  unfold w269440
  rw [mul_right_comm, mul_right_comm c]
  exact mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow p h)) ((Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ h).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right h)))
def w007812 (e : w579524 D C p) (r₀ c c' : ℕ) : Prop := (∀ x 𝔱 (f : ℕ) u, c ∣ f → w871026 D 𝔱 x → C.w180751 (e.v.σ ^ f) x x u →
  ∃ δ, w036862 D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, v080436 p M → Eqv p M δ (w277309 (u M))) ∧
  ∀ x 𝔱 δ' (g : w427199 D.n (w119390 p)) (f : ℕ), 0 < f → w871026 D 𝔱 x → w036862 D 𝔱 δ' → Lie.v298013 D.L g → (∀ a ∈ 𝔱, g *ᵥ w929975 p a = w929975 p a) →
    g ^ f = w342685 p δ' → ∃ δ, w036862 D 𝔱 δ ∧ δ ^ f = δ' ^ c' ∧ ∀ q, q.1.1 ∣ r₀ → (w342685 p δ).map (· q) = (g ^ c').map (· q)
def w452882 (e : w579524 D C p) : Prop := ∀ a ∈ e.w611110, Lie.v298013 D.L a ∧ a⁻¹ ∈ e.w611110 ∧ ∀ b ∈ e.w611110, a * b ∈ e.w611110
theorem w452882.v308409 (G : w452882 e) {a} (h : a ∈ e.w611110) : a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 :=
  have := (isUnit_iff_isUnit_det a).1 (G a h).1.1
  ⟨mul_nonsing_inv a this, nonsing_inv_mul a this⟩
variable {Y c₀ Λ} {P : w300491 e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : w508236 D.n} {r₀ c c' : ℕ}
theorem v424760.w679082 (R : w007812 e r₀ c c') (h3 : 3 < p) (w603763 : v424760 Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : w871026 D 𝔱 Z.y) :
    ∃ δ, w036862 D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ (f * c) • δ) ∧ w342685 p δ * Z.a = Z.a * γ ^ (f * c) := by
  obtain ⟨u, u', h1, h2, h4⟩ := w603763.frob.2.2.2 c
  obtain ⟨δ, i, j, k⟩ := R.1 _ 𝔱 _ u (dvd_mul_left c f) m h1
  refine ⟨δ, i, j, ?_⟩
  rw [← h4, w773678 hp.out h3 fun M l => w206640.2 fun q =>
    (w206640.1 (w480588 hp.out (k M l)) q).trans (w206640.1 (h2 M l.1 l.2.2) q)]
theorem v424760.w698839 (R : w007812 e r₀ c c') (G : w452882 e) (h3 : 3 < p) (hc : 0 < c) (hγ : γ ∈ w784683 D p 3)
    (w603763 : v424760 Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : w871026 D 𝔱 Z.y) (ta : w878625 Z.a 𝔱 γ) {x w' E j} (mv : w737117 (p ^ j) ⟨x, w'⁻¹, E⟩ Z)
    (k : ℕ) : ∃ α β : w427199 D.n ℚ, D.Hom D α ∧ D.Hom D β ∧ β * α = 1 ∧ α * β = 1 ∧ w962158 (p ^ j) α ∧ Z.a = w342685 p α * w'⁻¹ ∧
      w'⁻¹ * w' = 1 ∧ (∀ q, w153377 q 1 w'⁻¹) ∧ w871026 D (𝔱.map β.mulVecLin) x ∧
      (∀ g, w878625 Z.a 𝔱 g ↔ ∀ z ∈ 𝔱.map β.mulVecLin, g *ᵥ w' *ᵥ w929975 p z = w' *ᵥ w929975 p z) ∧
      ∃ δ, w036862 D (𝔱.map β.mulVecLin) δ ∧ IsIntegral ℤ ((p : ℚ) ^ (c' * k) • δ) ∧
        w' * w342685 p (δ ^ (f * c)) = γ ^ (c' * k * (f * c)) * w' ∧
        ∀ q : w661628 p, q.1.1 ∣ r₀ → (w' * w342685 p δ).map (· q) = (γ ^ (c' * k) * w').map (· q) := by
  obtain ⟨α, hα, w445233, w986238, -⟩ := mv
  have dα := w739145 hα
  obtain ⟨-, a, β, b', e1, e2, den⟩ := hα
  have hz := w892388 (e := e) w603763.on.1
  obtain ⟨w617143, w020316⟩ := G.v308409 hz
  have w087246 : w342685 p β * w342685 p α = 1 := by rw [← w439922, e1, w410623]
  have w694113 : w'⁻¹ = w342685 p β * Z.a := by rw [w986238, ← Matrix.mul_assoc, w087246, Matrix.one_mul]
  have w033666 : w'⁻¹ * (Z.a⁻¹ * w342685 p α) = 1 := by rw [w694113, Matrix.mul_assoc, ← Matrix.mul_assoc Z.a, w617143, Matrix.one_mul, w087246]
  have w574061 : w'⁻¹ * w' = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_nonsing_inv_iff.1 (IsUnit.of_mul_eq_one _ w033666)))
  have w727708 : w' * w342685 p β = Z.a⁻¹ := by
    rw [← Matrix.mul_one (w' * _), ← w617143, Matrix.mul_assoc, ← Matrix.mul_assoc _ Z.a, ← w694113, ← Matrix.mul_assoc,
      mul_eq_one_comm.1 w574061, Matrix.one_mul]
  have w586233 : Z.a⁻¹ * w342685 p α = w' := by rw [← w727708, Matrix.mul_assoc, w087246, Matrix.mul_one]
  have hF : 0 < f * c := Nat.mul_pos w603763.frob.1 hc
  obtain ⟨δ', i', j', k'⟩ := w603763.w679082 R h3 m
  have hg : ∀ n : ℕ, (Z.a * γ * Z.a⁻¹) ^ n = Z.a * γ ^ n * Z.a⁻¹ := fun n => (map_pow (w391106 w617143 w020316) γ n).symm
  have hw : ∀ n : ℕ, w' * (w342685 p β * (Z.a * γ * Z.a⁻¹) ^ n * w342685 p α) = γ ^ n * w' := fun n => by
    rw [hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w727708, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w020316, Matrix.one_mul,
      Matrix.mul_assoc, w586233]
  have w475049 : (Z.a * γ * Z.a⁻¹) ^ (f * c) = w342685 p δ' := by rw [hg, ← k', Matrix.mul_assoc, w617143, Matrix.mul_one]
  obtain ⟨δ, i, j₁, j₂⟩ := R.2 _ 𝔱 δ' (Z.a * γ * Z.a⁻¹) _ hF m i'
    (G _ ((G _ ((G _ hz).2.2 _ (w892388 hγ))).2.2 _ (G _ hz).2.1)).1 (fun z h => by rw [← mulVec_mulVec]; exact ta z h) w475049
  have w303567 : (δ ^ k) ^ (f * c) = δ' ^ (c' * k) := by rw [← pow_mul, mul_comm, pow_mul, j₁, pow_mul]
  refine ⟨α, β, a, b', e1, e2, dα, w986238, w574061, fun q => w694113 ▸ (w380440 (fun i i' => (den i' i).2) q).w078504 (w367226 w603763.on.1 q).1, ?_,
    fun g => ⟨?_, fun h z hz => ?_⟩, β * δ ^ k * α, (i.pow k).map a b' e1 e2, ?_, ?_, fun q hq => ?_⟩
  · have := m.map b' e1 e2
    rwa [w445233, ← w354353, e1, w221738] at this
  · rintro h _ ⟨z, hz, rfl⟩
    have := congrArg (Z.a⁻¹ *ᵥ ·) (h z hz)
    rw [mulVecLin_apply, ← w847931, mulVec_mulVec _ w', w727708]
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, w020316, Matrix.one_mul] using this
  · have := h _ ⟨z, hz, rfl⟩
    rw [mulVecLin_apply, ← w847931, mulVec_mulVec _ w', w727708] at this
    rw [← mulVec_mulVec, this, mulVec_mulVec, w617143, one_mulVec]
  · have := map_isIntegral_int (w391106 e1 e2) (w708925 hF (z := (p : ℚ) ^ (c' * k) • δ ^ k) (by
      rw [smul_pow, w303567, ← pow_mul, mul_comm, pow_mul, ← smul_pow]; exact j'.pow _))
    rwa [show w391106 e1 e2 _ = β * _ * α from rfl, Matrix.mul_smul, Matrix.smul_mul] at this
  · rw [← hw, show (β * δ ^ k * α) ^ (f * c) = β * _ * α from (map_pow (w391106 e1 e2) _ _).symm, w303567, w439922, w439922, w904070, ← w475049,
      ← pow_mul, mul_comm (f * c)]
  · let ev := (Pi.evalRingHom (fun q : w661628 p => ℚ_[q.1.1]) q).mapMatrix (m := Fin D.n)
    show ev (w' * w342685 p (β * δ ^ k * α)) = ev (γ ^ (c' * k) * w')
    rw [← hw, w439922, w439922, w904070, pow_mul]
    simp only [map_mul ev, map_pow ev _ k]
    rw [show ev (w342685 p δ) = ev ((Z.a * γ * Z.a⁻¹) ^ c') from j₂ q hq]
omit hp in
theorem w665324 {n l : ℕ} {H : w692049.w555103 n l} {R : Type} [CommRing R] {Λ Λ' : w476069.v574918 l} {A A' : Subring R} (h : Λ ≤ Λ') (h' : A ≤ A') :
    w476069.G H Λ A ≤ w476069.G H Λ' A' := sup_le_sup (Submonoid.closure_mono fun _ ⟨ν, u, a, b, c⟩ => ⟨ν, u, h' a, h' b, c⟩)
  (Submonoid.closure_mono fun _ ⟨i, a, b, x, c, d⟩ => ⟨i, a, h b, x, h' c, d⟩)
omit hp in
theorem w371469 {e : Loc p} {Λ b} (h : ∃ k ∈ w476069.G e.H Λ e.W.toSubring, b = k * e.H.w857491 e.μ e.ϖ) :
    b ∈ w476069.G e.H ⊤ ⊤ ∧ e.w698149 Λ e.μ b 1 := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨mul_mem (w665324 le_top le_top hk) ((le_sup_left : w476069.T _ _ ≤ _) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)),
    one_mem _, k, hk, 1, one_mem _, by rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _)]⟩
theorem w922166 {n : ℕ} (ν : ℂ → ℝ) (ϱ : w427199 n ℂ) : ∃ B : ℕ, ∀ i j, ν (ϱ i j) ≤ p ^ B := by
  obtain ⟨M, h⟩ := (Set.finite_range fun i : Fin n × Fin n => ν (ϱ i.1 i.2)).bddAbove
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt M (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)
  exact ⟨B, fun i j => (h ⟨(i, j), rfl⟩).trans hB.le⟩
omit hp in
theorem w280789.pow {q η} (h : w280789 (p := p) D q η) {m : ℕ} (hm : 0 < m) : w280789 D q (η ^ m) := fun k hk => by
  rw [← pow_mul]
  exact h _ (Nat.mul_pos hm hk)
omit hp in
theorem w889875 {n : ℕ} (y : w295602 n ℝ) : y ∈ w398963 (⊤ : w508236 n) := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp only [w729349, Pi.single_apply]; split_ifs <;> simp⟩)
theorem w588642.v403300 {c x h} (a : w588642 P c x h) (u : IsUnit h) : Function.Surjective P.E.mulVec := fun z => by
  obtain ⟨-, -, Q, ⟨d, -, α, ⟨-, -, β, -, -, e2, -⟩, -, -, w694113⟩, -, E₀, on, w033666⟩ := a
  obtain ⟨z', hz⟩ : h⁻¹ *ᵥ z ∈ LinearMap.range E₀.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ on).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  refine ⟨w933418.v083616 β *ᵥ z', ?_⟩
  rw [← w694113, w033666, mulVec_mulVec, Matrix.mul_assoc, show w933418.v083616 α * w933418.v083616 β = w933418.v083616 (α * β) from
    (Matrix.map_mul (f := Rat.castHom ℂ)).symm, e2, w933418.v083616, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one,
    ← mulVec_mulVec, show E₀ *ᵥ z' = _ from hz, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), one_mulVec]
theorem w903254 (h : w053045 P b γ) : v893965 D ⊤ 0 P.y ∧ w714334 ⊤ 0 ⊤ P := by
  obtain ⟨-, ⟨h, -, u, -, -, c, x, a, -⟩, -⟩ := h
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨⟨⟨hy, fun _ _ _ _ => trivial, w889875 _⟩, trivial, fun z _ => by simp [ad, w684624], fun _ _ h z _ => h z trivial,
    0, trivial, fun _ _ => trivial⟩, Set.ext fun z => ⟨fun _ _ _ => trivial, fun _ => ?_⟩⟩
  obtain ⟨z', rfl⟩ := a.v403300 (u.map e.K.subtype.mapMatrix) z
  refine ⟨z', ⟨by simp [ad], fun x _ => ?_⟩, rfl⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ z')]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, w889875 _, funext fun j => by
    simp only [v337716, Pi.single_apply]; split_ifs <;> simp⟩)
omit hp in
theorem w618419 {U : w508236 D.n} {t : w295602 D.n ℚ} {y : w295602 D.n ℝ} (hy : y ∈ w398963 U) (h : ∀ a ∈ U, ad D.L ℚ a *ᵥ t = 0) :
    ad D.L ℝ y *ᵥ w729349 t = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    have : ad D.L ℝ (w729349 a) = (ad D.L ℚ a).map (Rat.castHom ℝ) := Matrix.ext fun i j => by simp [ad, w729349, Matrix.sum_apply]
    exact funext fun i => this ▸ (RingHom.map_mulVec (Rat.castHom ℝ) _ t i).symm.trans (by rw [h a ha]; simp)
  | zero => simp [ad]
  | add a b _ _ ha hb => rw [show ad D.L ℝ (a + b) = ad D.L ℝ a + ad D.L ℝ b by simp [ad, add_smul, Finset.sum_add_distrib],
      add_mulVec, ha, hb, add_zero]
  | smul r a _ ha => rw [show ad D.L ℝ (r • a) = r • ad D.L ℝ a by simp [ad, Finset.smul_sum, smul_smul], smul_mulVec, ha, smul_zero]
omit hp in
theorem w242273 {n : ℕ} {θ z : w427199 n ℚ} (h : z ∈ Algebra.adjoin ℚ {θ}) : (minpoly ℚ z).natDegree ≤ (minpoly ℚ θ).natDegree := by
  rw [show minpoly ℚ z = minpoly ℚ (⟨z, h⟩ : Algebra.adjoin ℚ {θ}) from
    minpoly.algHom_eq (Algebra.adjoin ℚ {θ}).val Subtype.val_injective ⟨z, h⟩]
  refine (minpoly.natDegree_le _).trans ?_
  rw [← Subalgebra.finrank_toSubmodule, ← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic (Matrix.isIntegral θ))
    (minpoly.aeval ℚ θ)]
  exact (finrank_span_finset_le_card _).trans ((@Finset.card_image_le _ _ _ _ (_)).trans_eq (Finset.card_range _))
omit hp in
theorem w047275 {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    ∃ z : ℂ, IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  haveI := IntermediateField.finiteDimensional_adjoin_pair h.isIntegral h'.isIntegral
  let ⟨z, a, b⟩ := w288477 (IntermediateField.adjoin ℚ {ζ, ζ'})
  ⟨z, a, fun σ e => ⟨b σ e _ (IntermediateField.subset_adjoin _ _ (.inl rfl)), b σ e _ (IntermediateField.subset_adjoin _ _ (.inr rfl))⟩⟩

omit hp in
theorem w878788 : w211064 := by
  rintro S ⟨env, rec, root, w045498, grp, -, w857745, base, rat, w750611, w179563, tor, pass, w573453, theta, w008642, den, ord, -, -⟩ hb w481399 D w996693 r₀ hr h2
  obtain ⟨g, c1, ζ, w617143, env⟩ := env D w996693
  obtain ⟨w229224, ζ', hR, w020316, rec⟩ := rec D w996693
  obtain ⟨w908345, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, w209388, w574720⟩ := w047275 w617143 w020316
  obtain ⟨w234395, hY, w045498⟩ := w045498 D _ g w996693
  obtain ⟨c2, -, grp⟩ := grp D _ g w996693
  obtain ⟨w915672, -, w857745⟩ := w857745 D _ g w996693
  obtain ⟨w905775, -, base⟩ := base D _ g w996693
  obtain ⟨w383179, -, rat⟩ := rat D _ g w996693
  obtain ⟨w550517, -, w750611⟩ := w750611 D _ g w996693
  obtain ⟨w548892, -, w179563⟩ := w179563 D _ g w996693
  obtain ⟨w421463, -, tor⟩ := tor g.tow681938
  obtain ⟨w593578, hP, pass⟩ := pass D _ g w996693
  obtain ⟨w858088, -, w573453⟩ := w573453 D _ g w996693
  obtain ⟨w752463, -, ord⟩ := ord D _ g w996693
  obtain ⟨w670335, -, hb⟩ := hb D _ g w996693
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨w930378, den⟩ := den D
  have h0 : 0 < w908345 * (w593578 * w229224) := by positivity
  obtain ⟨w591178, -, w481399⟩ := w481399 r₀ _ hr.out.pos h0 D _ g w996693
  refine ⟨_, c1 + w229224 + w234395 + c2 + w915672 + w905775 + w383179 + w550517 + w548892 + w421463 + w593578 + w858088 + w752463 + w670335 + w591178 + r₀, z, h0, w209388,
    fun p v y u cp w942729 cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (w574720 _ hz).1
  have G : w452882 e := fun a h => ⟨((w857745 p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : w007812 e (3 * r₀) w229224 w908345 := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (w574720 _ hz).2, root p⟩
  obtain ⟨Y, w045498⟩ := w045498 p e eg (by omega)
  obtain ⟨E, b, γ, w573261, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, w305028, w449444, w550086, w173977⟩ := (w179563 p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk w573261 w942729 cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η w305028 w449444
  obtain ⟨w630743, w367541, w030712, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 w550086
  have wn := bs.2.2.2.2.2
  have w833695 := w750611 p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, w823203⟩ := tor p e.toLoc (congrArg w837581.tow681938 eg) (by omega) b {j ^ m} (w371469 wn).1 w833695.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem w630743 m, w833695.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) w367541), Commute.pow_left w030712 m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := w922166 (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, w603763⟩ := pass p e eg (by omega) _ Y w045498 ⊤ _ b γ ϱ B bs (w371469 wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := w603763.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := w573453 p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (w603763.fix _ _ pp (w823203 _ (Finset.mem_singleton_self _))) (w173977.pow hm)
  have ta := ta γ (w892388 bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (w593578 * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP w045498 (w903254 bs).1
    (w903254 bs).2 bs wn w603763 ha
  obtain ⟨α, β, -, -, -, -, -, -, w574061, w760360, mt', w204830, δ, d1, d2, d3, w485701⟩ := w603763.w698839 R G (by omega) hR bs.2.2.2.1 mt ta mv (w593578 * w229224)
  obtain ⟨t, ht, sp⟩ := (w008642 D _ x mt').2
  obtain ⟨θ, N, -, w507880, -, w742904⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (w618419 mt'.1.2.2 ((mt'.2 _).1 ht))
  have w321930 := w742904 1 one_pos
  rw [pow_one] at w321930
  have i0 : w036862 D _ θ := ⟨w507880.2.1, (w739145 w507880).2.1, fun z hz => (w321930.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have w609610 := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (w242273 w321930.1) 1) _)
  have w807418 := fun δ N' i => den _ x θ δ N N' mt' i0 i (w739145 w507880) w609610
  have w265582 := w414273 (E := (w234395 * w593578 * (a + 1) * p ^ (w593578 * (B + 1) + 1)) ^ w752463 + N + (N + 2) ^ w930378 * p ^ (w908345 * (w593578 * w229224)) +
      ((N + 2) ^ w930378 + (w908345 * (w593578 * w229224) + 1) * (f * w229224)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ w573261 lw (G.v308409 (w892388 bs.2.2.2.1)).1
    (fun q => (w367226 bs.2.2.2.1 q).2) w574061 w760360 mt' ((w204830 γ).1 ta) i0 (w739145 w507880) (w807418 θ 1 i0).2.1 ⟨(w807418 θ 1 i0).1, w609610⟩
    (fun δ N' i => (w807418 δ N' i).2.2) d1 d2 (Nat.mul_pos w603763.frob.1 hR) d3 w485701
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ w591178 ≤ p ^ (c1 + w229224 + w234395 + c2 + w915672 + w905775 + w383179 + w550517 + w548892 + w421463 + w593578 + w858088 + w752463 + w670335 + w591178 + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨w456038, w475049⟩ := w481399 p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk w573261 w265582
  refine ⟨_, _, x, w, _, θ, δ, w265582, ?_, fun w733844 => ?_, fun N g a b c d => (w475049 N g a b c d).trans (Nat.cast_le.2 le)⟩
  · rw [mul_comm w908345]
    exact ((mul_dvd_mul_right w603763.frob.2.2.1 w229224).trans (w472612 hR)).trans ((dvd_mul_right _ _).trans (w472612 hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := w456038 w733844
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩

end w581521.w380013
