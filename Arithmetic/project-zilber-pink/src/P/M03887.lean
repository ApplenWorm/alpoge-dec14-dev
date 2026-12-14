import P.M50284
import P.M77337
import P.M80342

set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w399838.w476069 (w534253 Sc w560715 w790953 w124175)
open w692049 (w555103)
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing MvPolynomial
theorem _root_.w399838.w476069.w670303 {n l : ℕ} (H : w555103 n l) (σ : Std H) {R₀ : ℕ} (hR : w399838.w524132 R₀) (sz : Sc R₀ H.L) : ∃ c ≤ w534253 R₀ 5, 0 < c ∧ ∀ _ : v574918 l,
    ∃ 𝒬 : Finset (MvPolynomial (Fin n) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ w399838.w476069.w353565 R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ w399838.w476069.w353565 R₀ 3) ∧ ∀ (k : Type) [Field k], v364617 c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : w295602 _ k,
    w111766 H y → w111766 H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y := by
  have hT := w560715 hR sz
  classical
  obtain ⟨c1, _, c0, h1⟩ := w124175 σ hR sz
  obtain ⟨c2, _, -, h2⟩ := w790953 σ sz hT.1
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : w295602 n k, ∃ t, v208099 H y t := fun k _ _ u y =>
    let ⟨γ, δ, w510753⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.w215411 δ (w510753 ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have w331914 := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : w284578 (σ.w370112 (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((w284578 (σ.w370112 (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom w331914.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((w490366 _ _ _).trans (ht.v584265 w331914 this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := w490366 (integralClosure A K).val.toRingHom (σ.w370112 (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact w172945 j t ▸ e ▸ ht.int _ w331914.tow161820 b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : w295602 n k) s, v208099 H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = w284578 (σ.w370112 (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, w747348, w583709⟩ := w958999 (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := w334141 (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (w747348 _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using w583709 (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := v208099.val δ (y := β' ∘ X) (by
      have := ht.map e w331914.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have w823203 := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at w823203
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (w284578 (σ.w370112 (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, w490366, w490366, t1]), w490366, w490366]
    exact (hs.map lam (h2 k u).1.two).v584265 (γ.map (residue O)) w823203
  refine ⟨c1 + c2, by omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, w399838.w476069.w731260 σ sz hR (ex ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit)
    (key ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit), fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (w558780 φ γ.two ((w749008 γ.two).le hg)), by
      rwa [← mulVec_mulVec, w026011]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.w605435 (y := y) a
  obtain ⟨s', hs'⟩ := σ.w605435 (y := y') a'
  obtain ⟨ω, w802905, w538570⟩ := w785362 (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.w413819 (Λ := ⊤) (by simpa using w802905)
  obtain ⟨g', -, w731638, -⟩ := γ.w086024 g1
  refine ⟨g, γ.w577893 ⟨g1, w, g2, by simpa using w802905⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [w550753, (γ.w484050 g1).1.w819044 w731638, hs, hs', show g * v201174 H s = v201174 H s' * g from Matrix.ext fun p q => ?_, mul_assoc, w731638, mul_one, sub_self]
  rw [v201174, v201174, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (w538570 _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]
end w581521.w476069
namespace w581521.w704916
open Matrix
open w933418 (v083616)
theorem _root_.w399838.w476069.w466578 {N l : ℕ} (H : w692049.w555103 N l) (hs : w476069.Std H) {R₀ : ℕ} (hR : w399838.w524132 R₀) (sz : w399838.w476069.Sc R₀ H.L) : ∃ c ≤ w399838.w476069.w534253 R₀ 3, ∀ (k : Type) [Field k] [IsAlgClosed k],
    w476069.v364617 c (⊤ : Subring k) → ∀ ψ : w427199 N k, Lie.v298013 H.L ψ → (∀ y, w476069.w111766 H y → ψ *ᵥ y = y) → ψ ∈ w476069.G H ⊤ (⊤ : Subring k) := by
  obtain ⟨c, b, -, c1⟩ := w399838.w476069.w790953 hs sz (w399838.w476069.w794091 hR)
  refine ⟨c, b, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.v675756
  refine w476069.w202949 (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem _root_.w399838.w476069.w806582 {N l : ℕ} (H : w692049.w555103 N l) (hs : w476069.Std H) {R₀ : ℕ} (hR : w399838.w524132 R₀) (sz : w399838.w476069.Sc R₀ H.L) :
    ∃ c ≤ w399838.w476069.w534253 R₀ 3, ∀ (k : Type) [Field k], w476069.v364617 c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : w427199 N k),
      g ∈ w476069.G H ⊤ (⊤ : Subring k) → w961310 H μ g → g ∈ w476069.G H (w476069.w095070 ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, _ : c1 ≤ w399838.w476069.w534253 R₀ 3, -, hc1⟩ := w399838.w476069.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ w399838.w476069.w534253 R₀ 3, -, w009678⟩ := w399838.w476069.w641148 N l H hs R₀ hR sz
  refine ⟨max c1 c2, by omega, fun k _ w112801 μ g hg hgr => ?_⟩
  have w656333 := w494226 (le_max_left _ _) w112801
  have w927031 := w494226 (le_max_right _ _) w112801
  obtain ⟨-, w417284, hx1⟩ := hc1 ⊤ k ⊤ w656333
  obtain ⟨-, w137131, -⟩ := hc1 (w476069.w095070 ⊤ μ) k ⊤ w656333
  obtain ⟨w760305, -, g', -, hgg'⟩ := w417284 g hg
  have w557112 : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, w566702⟩ := (w009678 ⊤ k w927031 μ g w760305).2 inferInstance hg (w593143 μ g hgr w557112)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, w476069.x H i a * w476069.x H i b = w476069.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, w573381, w411760⟩ := w992024 hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp w411760
  obtain ⟨-, -, m', hm', hmm'⟩ := w137131 m hm
  have w690053 : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have w147096 : w961310 H μ m' := (w491314 ⊤ m' hm').2
  have w577635 : w706374 H (-μ) (u - 1) := w524935 ⊤ ⊤ (-μ) u hu
  have w403388 : w706374 H μ (v - 1) := w524935 ⊤ ⊤ μ v w573381
  have w955374 : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [w566702]; simp only [mul_assoc]
  have w561988 : w706374 H μ (g * (v - 1) * m') := w374151 (w019192 hgr w403388) w147096
  have e : u = g * m' + g * (v - 1) * m' := by rw [w955374]; noncomm_ring
  have hg' : w961310 H μ (g * m') := w258171 hgr w147096
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := w577635 i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := w561988 i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, w690053, mul_one]
  rw [this]; exact hm
theorem _root_.w399838.w476069.w015186 {N l : ℕ} (H : w692049.w555103 N l) (hs : w476069.Std H) {R₀ : ℕ} (hR : w399838.w524132 R₀) (sz : w399838.w476069.Sc R₀ H.L) :
    ∃ c ≤ w399838.w476069.w534253 R₀ 7, ∃ 𝒬 : Finset (MvPolynomial (Fin N) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ w399838.w476069.w353565 R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ w399838.w476069.w353565 R₀ 3) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k], w476069.v364617 c (⊤ : Subring k) → ∀ g : w427199 N k,
        (g ∈ w476069.G H ⊤ ⊤ ↔ Lie.v298013 H.L g ∧ ∀ Q ∈ 𝒬, w582664 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, _ : c1 ≤ w399838.w476069.w534253 R₀ 3, -, hc1⟩ := w399838.w476069.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ w399838.w476069.w534253 R₀ 7, -, w009678⟩ := w399838.w476069.v905798 N l H hs R₀ hR sz
  obtain ⟨w915672, _, -, hc3⟩ := w399838.w476069.w670303 H hs hR sz
  obtain ⟨w905775, _ : w905775 ≤ w399838.w476069.w534253 R₀ 4, -, w148024⟩ := w399838.w476069.w948444 N l H hs R₀ hR sz
  obtain ⟨w383179, _, w377287⟩ := w399838.w476069.w466578 H hs hR sz
  obtain ⟨𝒟, w196587, w438711⟩ := w009678 ⊤
  obtain ⟨𝒬, w779251, w384668⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max w915672 w905775)) w383179, by have := w399838.w476069.w560715 hR sz; omega, 𝒬, w779251, fun k _ _ w112801 g => ?_⟩
  have w656333 : w476069.v364617 c1 (⊤ : Subring k) := w494226 (by omega) w112801
  have w927031 : w476069.v364617 c2 (⊤ : Subring k) := w494226 (by omega) w112801
  have w861008 : w476069.v364617 w915672 (⊤ : Subring k) := w494226 (by omega) w112801
  have w496323 : w476069.v364617 w905775 (⊤ : Subring k) := w494226 (by omega) w112801
  have w849472 : w476069.v364617 w383179 (⊤ : Subring k) := w494226 (by omega) w112801
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ w656333
  obtain ⟨w375737, w314142⟩ := w384668 k w861008
  have w180066 : ∀ h ∈ w476069.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => w375737 Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (w587902 g Q).mpr (w180066 g hg Q hQ)⟩
  rintro ⟨w760305, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (w587902 g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, w219224, w058584, e⟩, -⟩ := (w438711 k w927031 g).mp w760305
  rw [hKG] at w058584
  obtain ⟨-, -, w449888, hkk', w611000⟩ := hG w219224 w058584
  have w168132 : w449888 * w219224 = 1 := mul_eq_one_comm.mp w611000
  set φ := g * w449888 with hφ
  have hφg : φ * w219224 = g := by rw [hφ, mul_assoc, w168132, mul_one]
  have w858653 : Lie.v298013 H.L φ := w104923 w760305 (hG w449888 hkk').1
  have w985744 : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q w544475 y
    rw [hφ, ← mulVec_mulVec, hQ' Q w544475, w180066 w449888 hkk' Q w544475]
  obtain ⟨b, -, hb⟩ := w927031
  have w792448 : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, w611000, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have w697945 : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [w792448] at hij
    refine w196587 δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, w073455, w610743⟩ := (w148024 ⊤ k w496323).2.2
  have w167635 : ∀ y, w476069.w111766 H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, w627839, hw⟩ := w314142 y (φ *ᵥ y) hy (w397205 hs φ w697945 y hy) fun P hP => (w985744 P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := w610743 w w627839
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, w400643 ⊤ t ht y hy]⟩
  set P : w427199 N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, w476069.w111766 H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have w595624 : ∀ y, w476069.w111766 H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, w870478⟩ : ∃ w ∈ 𝒩, ∀ y, w476069.w111766 H y → φ *ᵥ y = w *ᵥ y := by
    by_contra w713276
    push_neg at w713276
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, w865456⟩ := w713276 w.1 w.2
      apply w865456
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, w595624 y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := w167635 (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have w500528 : w₀ ∈ w476069.G H ⊤ (⊤ : Subring k) := (w073455 hw₀).1
  obtain ⟨w123552, -, w₀', w568473, w190037⟩ := hG w₀ w500528
  have w366646 : w₀' * w₀ = 1 := mul_eq_one_comm.mp w190037
  have hψ : w₀' * φ ∈ w476069.G H ⊤ (⊤ : Subring k) := by
    refine w377287 k w849472 (w₀' * φ) (w104923 (hG w₀' w568473).1 w858653) fun y hy => ?_
    rw [← mulVec_mulVec, w870478 y hy, mulVec_mulVec, w366646, one_mulVec]
  have : g = w₀ * (w₀' * φ) * w219224 := by rw [← mul_assoc, w190037, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem w500528 hψ) w058584
end w581521.w704916
