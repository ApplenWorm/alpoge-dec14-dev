import P.M67903

namespace w439130.w893729.w052580.w844756
open w614923

variable {A S k : Type} [CommRing A] [CommRing S] [Algebra A S] [Field k] [Algebra A k]

abbrev v511422 {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Derivation A S S) (y : ι → S) : S :=
  (Matrix.of fun i j => d j (y i)).det

theorem w743817 (d : Fin 2 → Derivation A S S) (ρ : S →ₐ[A] k) (e G α β γ : S) (U : Fin 2 → S)
    (h : e * G = α * (U 0 * U 0) + β * (U 0 * U 1) + γ * (U 1 * U 1)) (hU : ∀ i, ρ (U i) = 0) (hG : ρ G = 0)
    (hd : ∀ i, ρ (d i G) = 0) :
    ρ e ^ 2 * ρ (v511422 d fun i => d i G) = (4 * ρ α * ρ γ - ρ β ^ 2) * ρ (v511422 d U) ^ 2 := by
  have key : ∀ i j, ρ e * ρ (d j (d i G)) = 2 * ρ α * ρ (d i (U 0)) * ρ (d j (U 0)) +
      ρ β * (ρ (d i (U 0)) * ρ (d j (U 1)) + ρ (d j (U 0)) * ρ (d i (U 1))) +
        2 * ρ γ * ρ (d i (U 1)) * ρ (d j (U 1)) := fun i j => by
    have := congr(ρ (d j (d i $h)))
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, hU, hG, hd] at this
    linear_combination this
  simp only [Matrix.det_fin_two, Matrix.of_apply, map_sub, map_mul]
  have : ρ e ^ 2 * (ρ (d 0 (d 0 G)) * ρ (d 1 (d 1 G)) - ρ (d 1 (d 0 G)) * ρ (d 0 (d 1 G))) =
    (ρ e * ρ (d 0 (d 0 G))) * (ρ e * ρ (d 1 (d 1 G))) - (ρ e * ρ (d 1 (d 0 G))) * (ρ e * ρ (d 0 (d 1 G))) := by ring
  rw [this, key, key, key, key]
  ring

theorem v485831 [IsAlgClosed k] (b c : k) (h : 4 * c - b ^ 2 ≠ 0) :
    ∃ t, t ^ 2 - b * t + c = 0 ∧ t ≠ 0 ∧ 2 * t - b ≠ 0 := by
  suffices ∃ t, t ^ 2 - b * t + c = 0 ∧ t ≠ 0 by
    obtain ⟨t, h1, h2⟩ := this
    exact ⟨t, h1, h2, fun h3 => h (by linear_combination 4 * h1 - (2 * t - b) * h3)⟩
  by_cases hc : c = 0
  · exact ⟨b, by rw [hc]; ring, by rintro rfl; simp [hc] at h⟩
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (Polynomial.C 1 * .X ^ 2 + .C (-b) * .X + .C c)
      (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at ht
    exact ⟨t, by linear_combination ht, by rintro rfl; exact hc (by linear_combination ht)⟩

theorem v807101 [IsAlgClosed k] (ρ : S →ₐ[A] k) (b c r : S) (h : 4 * ρ c - ρ b ^ 2 ≠ 0) (hr : ρ r ≠ 0) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra S T) (_ : Algebra A T) (_ : IsScalarTower A S T) (_ : Algebra.Etale S T)
      (ρ' : T →ₐ[A] k) (t : T), (∀ s, ρ' (algebraMap S T s) = ρ s) ∧
        t ^ 2 - algebraMap S T b * t + algebraMap S T c = 0 ∧ IsUnit (t * algebraMap S T r) := by
  obtain ⟨t, h1, h2, h3⟩ := v485831 _ _ h
  algebraize [ρ.toRingHom]
  have e : ∀ s, algebraMap S k s = ρ s := fun _ => rfl
  have : Nontrivial S := ρ.toRingHom.domain_nontrivial
  let P : StandardEtalePair S :=
    { f := .X ^ 2 - .C b * .X + .C c
      monic_f := by monicity!
      g := (2 * .X - .C b) * (.X * .C r)
      cond := ⟨.X * .C r, 0, 1, by simp [Polynomial.C_ofNat, one_add_one_eq_two]⟩ }
  have hP : P.HasMap t := ⟨by simpa [P, e] using h1, by simp [P, e, h2, h3, hr, map_ofNat]⟩
  let : Algebra A P.Ring := ((algebraMap S P.Ring).comp (algebraMap A S)).toAlgebra
  have : IsScalarTower A S P.Ring := .of_algebraMap_eq fun _ => rfl
  refine ⟨P.Ring, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (P.lift t hP).restrictScalars A, P.X, fun s => (P.lift t hP).commutes s, ?_, ?_⟩
  · simpa [P] using P.hasMap_X.1
  · have := P.hasMap_X.2
    simp only [P, map_mul (Polynomial.aeval _), Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact isUnit_of_mul_isUnit_right this

theorem w314033 {T ι : Type} [CommRing T] [Algebra A T] [Fintype ι] [DecidableEq ι] (φ : S →+* T)
    {d : ι → Derivation A S S} {d' : ι → Derivation A T T} (h : ∀ i s, d' i (φ s) = φ (d i s)) (y : ι → S) :
    v511422 d' (fun i => φ (y i)) = φ (v511422 d y) := by
  rw [RingHom.map_det]
  simp only [v511422, h]
  rfl

theorem split [IsAlgClosed k] {u : Fin 2 → S} {d : Fin 2 → Derivation A S S} (hc : v209447 u d) (ρ : S →ₐ[A] k)
    (e G α β γ s w : S) (U : Fin 2 → S) (h : e * G = α * (U 0 * U 0) + β * (U 0 * U 1) + γ * (U 1 * U 1))
    (hU : ∀ i, ρ (U i) = 0) (hG : ρ G = 0) (hd : ∀ i, ρ (d i G) = 0) (hH : ρ (v511422 d fun i => d i G) ≠ 0)
    (he : ρ e ≠ 0) (hs : ρ s ≠ 0) (hw : ρ w ≠ 0) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra A T) (φ : S →ₐ[A] T) (ρ' : T →ₐ[A] k) (y : Fin 2 → T),
      φ.toRingHom.Etale ∧ (MvPolynomial.aeval y : _ →ₐ[A] T).toRingHom.Etale ∧ (∀ s, ρ' (φ s) = ρ s) ∧
        (∀ i, ρ' (y i) = 0) ∧ IsUnit (φ s) ∧ IsUnit (φ w) ∧ φ s * φ G = -φ w * (y 0 * y 1) := by
  have h1 := w743817 d ρ e G α β γ U h hU hG hd
  obtain ⟨T, _, _, _, _, _, ρ', t, hρ, ht, hu⟩ := v807101 ρ β (α * γ) (e * s * w) (fun h0 => by
    rw [mul_assoc, ← map_mul, h0, zero_mul] at h1
    exact mul_ne_zero (pow_ne_zero 2 he) hH h1) (by simp [he, hs, hw])
  obtain ⟨d', hc', hd'⟩ := hc.v973109 T
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  set φ := algebraMap S T
  let y : Fin 2 → T := ![-φ s ^ 2 * z * (φ α * φ (U 0) + t * φ (U 1)), t * φ (U 0) + φ γ * φ (U 1)]
  have hy : ∀ i, ρ' (y i) = 0 := by simp [y, hρ, hU]
  have h2 : φ s * φ G = 0 * (y 0 * y 0) + -φ w * (y 0 * y 1) + 0 * (y 1 * y 1) := by
    have := congr(φ $h)
    simp only [map_mul, map_add] at this ht hz
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (φ w * φ s ^ 2 * z * t) * this - φ s * φ G * hz - φ w * φ s ^ 2 * z * φ (U 0) * φ (U 1) * ht
  have h3 := w743817 d' ρ' _ _ _ _ _ y h2 hy (by rw [hρ, hG]) fun i => by rw [hd', hρ, hd]
  have h4 : IsUnit (ρ' (v511422 d' y)) := Ne.isUnit fun h0 => by
    simp only [hd'] at h3
    rw [w314033 φ hd', h0, hρ, hρ] at h3
    exact mul_ne_zero (pow_ne_zero 2 hs) hH (by simpa using h3)
  obtain ⟨d'', w120835⟩ := hc'.v108557 y
  simp only [map_mul] at hu
  have l : ∀ x, IsLocalization.Away.liftAlgHom (S := Localization.Away (v511422 d' y)) (v511422 d' y) h4
    (algebraMap T _ x) = ρ' x := fun x => IsLocalization.Away.lift_eq _ h4 x
  refine ⟨Localization.Away (v511422 d' y), inferInstance, inferInstance, IsScalarTower.toAlgHom A S _,
    IsLocalization.Away.liftAlgHom (v511422 d' y) h4, fun i => algebraMap T _ (y i),
    RingHom.etale_algebraMap.mpr inferInstance, w120835.v508129, fun x => (l (φ x)).trans (hρ x),
    fun i => (l _).trans (hy i), ?_, ?_, ?_⟩
  · exact (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu))).map (algebraMap T _)
  · exact (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu)).map (algebraMap T _)
  · have := congr(algebraMap T (Localization.Away (v511422 d' y)) $h2)
    simp only [zero_mul, zero_add, add_zero, map_mul, map_neg] at this
    exact this

theorem v393700 [IsNoetherianRing S] {u : Fin 2 → S} {d : Fin 2 → Derivation A S S} (hc : v209447 u d) (τ : S →ₐ[A] S)
    (hτ : ∀ s, τ (τ s) = τ s) (g : S) (hg : ∀ i, τ (d i g) = 0) (U : Fin 2 → S) (hU : ∀ i, U i = u i - τ (u i)) :
    ∃ e α β γ, τ e = 1 ∧ e * (g - τ g) = α * (U 0 * U 0) + β * (U 0 * U 1) + γ * (U 1 * U 1) := by
  let I : Ideal S := RingHom.ker τ
  have hI : ∀ s, s - τ s ∈ I := fun s => by simp [I, RingHom.mem_ker, hτ]
  let D : Derivation A S (S ⧸ I * I) := Derivation.mk'
    ((Ideal.Quotient.mkₐ A (I * I)).toLinearMap ∘ₗ (LinearMap.id - τ.toLinearMap)) fun s t => by
      change Ideal.Quotient.mk _ (s * t - τ (s * t)) = Ideal.Quotient.mk _ (s * (t - τ t) + t * (s - τ s))
      rw [eq_comm, Ideal.Quotient.eq, map_mul]
      convert Ideal.mul_mem_mul (hI s) (hI t) using 1
      ring
  have key : ∀ s, s - τ s - (d 0 s * U 0 + d 1 s * U 1) ∈ I * I := fun s => by
    have := hc.v113546 D s
    rw [Fin.sum_univ_two] at this
    rw [← Ideal.Quotient.eq, hU, hU]
    exact this
  have hUI : ∀ i, U i ∈ I := fun i => hU i ▸ hI _
  obtain ⟨e, he, w681963⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := I) (N := Ideal.span {U 0, U 1})
    (N' := I) (P := I) (IsNoetherian.noetherian _) le_rfl fun s hs => by
      have h0 : τ s = 0 := hs
      have := key s
      rw [h0, sub_zero] at this
      exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_pair.mpr ⟨d 0 s, d 1 s, rfl⟩, _, this, by ring⟩
  have h1 : g - τ g ∈ I * I := by
    have := add_mem (key g) (add_mem (Ideal.mul_mem_mul (I := I) (hg 0) (hUI 0)) (Ideal.mul_mem_mul (I := I) (hg 1) (hUI 1)))
    rwa [sub_add_cancel] at this
  have h2 : ∀ x ∈ I * I, ∃ α β γ, e * e * x = α * (U 0 * U 0) + β * (U 0 * U 1) + γ * (U 1 * U 1) := fun x hx => by
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) ?_
    · obtain ⟨a0, a1, ha⟩ := Ideal.mem_span_pair.mp (w681963 (Submodule.smul_mem_pointwise_smul a e I ha))
      obtain ⟨w277002, w747348, hb⟩ := Ideal.mem_span_pair.mp (w681963 (Submodule.smul_mem_pointwise_smul b e I hb))
      rw [smul_eq_mul] at ha hb
      exact ⟨a0 * w277002, a0 * w747348 + a1 * w277002, a1 * w747348, by linear_combination -(e * b) * ha - (a0 * U 0 + a1 * U 1) * hb⟩
    · rintro x y ⟨a, b, c, h⟩ ⟨a', b', c', h'⟩
      exact ⟨a + a', b + b', c + c', by linear_combination h + h'⟩
  obtain ⟨α, β, γ, h⟩ := h2 _ h1
  have : τ e = 1 := by simpa [I, RingHom.mem_ker, sub_eq_zero] using he
  exact ⟨e * e, α, β, γ, by rw [map_mul, this, one_mul], h⟩

end w439130.w893729.w052580.w844756
