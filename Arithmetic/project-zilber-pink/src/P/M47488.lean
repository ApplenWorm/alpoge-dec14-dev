import P.M26471
import P.M21126

set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w399838.w476069 (w982008 w534253 Sc w560715 w815227 w790953 w737895 w841065 w818715 w277978)
open w692049 (w555103)
open w581521.w476069.w886635
theorem _root_.w399838.w476069.v675756 : w982008 (w534253 · 4) w672629 rfl := by
  intro n l H σ R₀ hR sz
  have hT := w560715 hR sz
  obtain ⟨c₀, _, hc₀⟩ := w737895 σ sz hT.1
  choose op w825371 w942730 using σ.w224517
  have w759933 : ∀ i, w581521.w825663 H.L ℤ i (op i) ≠ 0 := fun i h => w942730 i (by
    have : w581521.w825663 H.L ℝ i (op i) = ((w581521.w825663 H.L ℤ i (op i) : ℤ) : ℝ) := by simp [w581521.w825663]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, _, hc1⟩ : ∃ c1 ≤ w534253 R₀ 3, ∀ i : Fin n, (w581521.w825663 H.L ℤ i (op i)).natAbs ≤ c1 :=
    ⟨_, le_rfl, fun i => (sz.w825663 _ _).w731930 hT.1 ((by omega : 4 ≤ R₀).trans (Nat.le_self_pow (by omega) R₀))⟩
  refine ⟨c₀ + c1 + 2, by beta_reduce; omega, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : w112899 H O := let δ := hc₀ _ (by omega) O hu; ⟨δ.1, δ.2, δ.3, δ.4, δ.5⟩
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (w581521.w825663 H.L O i (op i)) := fun i _ => by
    have : w581521.w825663 H.L O i (op i) = ((w581521.w825663 H.L ℤ i (op i) : ℤ) : O) := by simp [w581521.w825663]
    rw [this]
    exact w841299 hu (w759933 i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => w801516 γ w825371 hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact w321206 I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy
end w581521.w476069
namespace w581521.w476069
open Matrix w581521.L
open w399838.w476069 (w982008 w534253 Sc w560715 w815227 w790953 w737895 w841065 w818715 w277978)
open w692049 (w555103)
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing PowerSeries
theorem _root_.w399838.w476069.w124175 {n l : ℕ} {H : w555103 n l} (σ : Std H) {R₀ : ℕ} (hR : w399838.w524132 R₀) (sz : Sc R₀ H.L) : ∃ c ≤ w534253 R₀ 3 + w534253 R₀ 4, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    w753623 H k ∧ w112899 H k ∧ ∀ Λ, w503306 H k Λ :=
  let ⟨c, p, a, b⟩ := w790953 σ sz (w399838.w476069.w794091 hR); let ⟨d, q, _, e⟩ := w399838.w476069.v675756 n l H σ R₀ hR sz
  ⟨c + d, add_le_add p q, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (v011509.w035940 (v011509.w414567 (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
open w399838.w476069 (w124175)
theorem _root_.w399838.w476069.w833695 : w982008 (w534253 · 5) w744042 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c, _, c0, hc⟩ := w124175 σ hR sz
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, w510753⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.w089991 δ (w510753 Λ), fun y h => w749008 γ.two ▸ γ.w033705 δ (w510753 Λ) h,
    fun t a t' b h c e => (γ.w156714 δ a b c e).imp fun s f => ⟨γ.w577893 f.1, f.2⟩⟩
end w581521.w476069
namespace w581521.w476069
open Matrix w581521.L
open w399838.w476069 (w982008 w534253 Sc w560715 w815227 w790953 w737895 w841065 w818715 w277978)
open w692049 (w555103)
open v011509 (v174850 w189449 w112899 w682062)
open w399838.w476069 (w124175)
open IsLocalRing MvPolynomial
theorem _root_.w399838.w476069.v308409 : w982008 (w534253 · 5) w763814 rfl := fun n l H σ R₀ hR sz => by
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
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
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
namespace w581521.w476069
open Matrix w581521.L
open w399838.w476069 (w982008 w534253 Sc w560715 w815227 w790953 w737895 w841065 w818715 w277978)
open w692049 (w555103)
open v011509 (v174850 w189449 w112899 w682062)
open w399838.w476069 (w124175)
open IsLocalRing
theorem _root_.w399838.w476069.w050328 : w982008 (w534253 · 5) w193571 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c1, _, c0, h1⟩ := w124175 σ hR sz
  obtain ⟨c2, _, -, h2⟩ := w790953 σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ τ e ζ ok w012213 pr w617143 t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', w510753⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have w823203 : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ w012213.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← w873033] at hn
  obtain ⟨h, a1, _, a2, u, a3, w560602, w531508⟩ := γ'.w089991 δ' (w510753 Λ) (w558780 _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := v011509.w468405.1 a2
  obtain ⟨-, w747348, w583709⟩ := γ'.w257265 (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, v558972 (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [v558972, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow w531508, ← (γ'.w667625 a1).1.mul_left_inj, ← (SemiconjBy.pow_right w560602 e).eq, ← q, ← w219274 w823203, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (w445020 (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.w171840.1 a3).2 fun j ih => by
    have := w502688 (w159407 (v011509.v674825 Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.w171840.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, w583709, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [v011509.w150603, diagonal_pow, f, v011509.w408466] using congrFun₂ w747348 b b)
  replace a1 := w036939 _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have w020316 : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← w823203, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, w617143]; simp)))))
  obtain ⟨d, d1, d2, d3, w485701⟩ : ∃ d, d = H.w857491 (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, w202949 (v011509.w821735 _ _), by rw [w956639, w020316], by rw [w943659, w617143, w880083]⟩
  obtain ⟨d', w531433, w644158, -⟩ := γ.w086024 d2
  obtain ⟨k, w456038, -, w475049⟩ := γ.w754315 δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.w484050 d2).1 w644158
    (fun _ a => w294660 (γ.w484050 d2).2 a (v011509.v674825 Λ)) (mul_mem hg w531433) (fun A _ _ J ρ sj r1 _ w080042 w773159 y w223984 p p' p1 p2 => by
      have w587179 := γ.map (algebraMap O A)
      have s2 := w558780 (algebraMap O A) γ.two d2
      have w624511 := congrArg (algebraMap O A).mapMatrix d3
      have w886459 := congrArg (algebraMap O A).mapMatrix w485701
      have w407511 := w063958 (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← w219274 r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at w407511
      rw [v817012, ← r1, ← v817012] at w624511
      rw [map_pow, map_one] at w886459
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → w295602 n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ w832909 H Λ J ∧ v558972 ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [v558972, S, w611040]⟩ fun m ih =>
          have a := w729760 ρ w773159 (fun _ a => w294660 (w587179.w484050 s2).2 a (v011509.v674825 Λ)) ih.1
          ⟨add_mem w223984 a, by
            rw [v558972, ih.2, map_mul, map_pow, w624511, map_add, map_one, w600122, mul_assoc, ← mul_assoc D, mul_add, (w587179.w484050 s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, w230487 w080042 w223984 a, mul_assoc, pow_succ']⟩
      have w649985 : S e = 0 := w587179.inj (add_eq_left.1 (((S1 e).2.trans (by rw [w886459, mul_one])).symm.trans (w407511.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ w012213.map (algebraMap O A)).exists_left_inv
      have w831177 := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [w649985, show S 0 = 0 from rfl, add_zero, add_zero] at w831177
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, w831177]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (w862089.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, w560602, mul_one, v817012, ← w823203, d1, w956639, v011509.w495937]
        exact congrArg (v011509.w150603 H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, w456038, _, d1 ▸ w475049⟩
end w581521.w476069
namespace w581521.w476069
open Matrix w581521.L
open w399838.w476069 (w982008 w534253 Sc w560715 w815227 w790953 w737895 w841065 w818715 w277978)
open w692049 (w555103)
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing MvPolynomial w581521.E.w897445
theorem _root_.w399838.w476069.v551462 : w982008 (w534253 · 4) w275654 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c1, _, c0, h1⟩ := w790953 σ sz hT.1
  obtain ⟨c2, _, h2⟩ := w841065 σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ _ τ q θ hq ok t1 aut w283160 g hg => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add O ok.unit'
  have μ := h2 _ le_add_self _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have γ' := γ.map (residue O)
  obtain ⟨θ', e⟩ := aut.1.exists_right_inv
  have w374330 : ∀ {A : Type} [CommRing A] (φ : O →+* A), φ.mapMatrix θ ∈ w646443 H A Λ ∧ φ.mapMatrix θ ∈ w646443 H A (Λ : Set _)ᶜ := fun φ =>
    ⟨w992252.2 fun a b p q => (congrArg φ (by_contra fun z => p ((w283160 a b z).2 q))).trans (map_zero φ),
      w992252.2 fun a b p q => (congrArg φ (by_contra fun z => q ((w283160 a b z).1 (not_not.1 p)))).trans (map_zero φ)⟩
  have fr : ∀ h : w427199 n O, ((residue O).mapMatrix h).map (· ^ q) = (residue O).mapMatrix (τ.mapMatrix h) := fun h =>
    Matrix.ext fun a b => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq.2 (t1 _)).symm
  have e1 : (residue O).mapMatrix θ * (residue O).mapMatrix θ' = 1 := by rw [← map_mul, e, map_one]
  have := γ'.v113605 (Λ := Λ)
  obtain ⟨_, a1, a2⟩ := w495300 γ'.w086024 (⨅ a ∈ G H Λ ⊤, RingHom.ker (ev (.id _) a)) (fun A => ⟨fun a f b => (iInf₂_le A a : _ ≤ RingHom.ker _) b,
    fun a => γ'.v417229 (δ.map (residue O)) μ fun f b => a f (by simpa only [Ideal.mem_iInf, RingHom.mem_ker] using b)⟩) hq e1 (fun a b => by
      obtain ⟨h, c, rfl⟩ := w036939 (residue O) γ.two residue_surjective b
      exact γ'.w796445 (δ.map (residue O)) μ (w791900 (residue O) aut.2) e1 (w374330 (residue O)).1 (w374330 (residue O)).2
        (by rw [fr]; exact w558780 _ γ.two (w558780 τ γ.two c))) (w558780 (residue O) γ.two hg)
  obtain ⟨h, a3, rfl⟩ := w036939 (residue O) γ.two residue_surjective a1
  obtain ⟨r, r1, -, r2⟩ := γ.w754315 δ (maximalIdeal O) (g := g * θ) τ (fun a b => by simpa using add_mem (t1 a) (Ideal.pow_mem_of_mem _ b q (by omega)))
    aut.2 e (w374330 (.id O)).1 (by rwa [mul_assoc, e, mul_one]) (fun A _ _ J ρ sj s1 s2 _ w886459 y w223984 _ _ _ _ => by
      have := Module.Finite.of_surjective (Algebra.linearMap O A) sj
      have z : ∀ a ∈ maximalIdeal O, ∀ v : (w832909 H Λ J).restrictScalars O, a • v = 0 := fun a b v =>
        Subtype.ext (funext fun i => s2 a b _ (v.2.2 i trivial))
      obtain ⟨f, hf⟩ : ∃ f : (w832909 H Λ J).restrictScalars O →+ (w832909 H Λ J).restrictScalars O, ∀ v, (f v).1 = (algebraMap O A).mapMatrix θ *ᵥ (ρ ∘ v.1) :=
        ⟨AddMonoidHom.mk' (fun v => ⟨_, w729760 ρ w886459 (w374330 (algebraMap O A)).1 v.2⟩) fun a b => Subtype.ext (show _ *ᵥ (ρ ∘ (a.1 + b.1)) = _ *ᵥ (ρ ∘ a.1) + _ *ᵥ (ρ ∘ b.1) by
          rw [← mulVec_add]; exact congrArg _ (funext fun i => map_add ρ _ _)), fun _ => rfl⟩
      obtain ⟨v, w573381⟩ := w570323 f hq z (fun a v => by
          rw [← zero_add (a ^ q • _), ← z _ (t1 a) (f v), ← add_smul, sub_add_cancel]
          refine Subtype.ext ?_
          rw [hf, Submodule.coe_smul, Submodule.coe_smul, hf, ← mulVec_smul]
          exact congrArg _ (funext fun i => by simp [Algebra.smul_def, show ρ (algebraMap O A a) = _ from RingHom.congr_fun s1 a])) ⟨y, w223984⟩
      exact ⟨v, v.2, (congrArg Subtype.val w573381).trans (hf v)⟩) a3 (w862089.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, map_mul, ← mul_assoc, a2, fr, mul_assoc, mul_eq_one_comm.1 e1, mul_one]))
  exact ⟨r, r1, (mul_assoc _ _ _).trans r2⟩
end w581521.w476069
namespace w581521.w476069
open Matrix w581521.L
open w399838.w476069 (w982008 w534253 Sc w560715 w815227 w790953 w737895 w841065 w818715 w277978)
open w692049 (w555103)
theorem _root_.w399838.w476069.v509967 : w982008 (w534253 · 3) w968118 rfl := fun n l H σ _ hR sz =>
  ⟨1, (by have := w560715 hR sz; omega : 1 ≤ w534253 _ 3), one_pos, (w336384 n l H σ).choose_spec.2⟩
end w581521.w476069
