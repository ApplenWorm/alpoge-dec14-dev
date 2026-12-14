import P.M76673
import P.M34768
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing MvPolynomial w581521.E.w897445
variable {Λ : v574918 l} {k : Type} [Field k] {g g' θ θ' : w427199 n k}

def ev (c : k →+* R) (P : w427199 n R) : MvPolynomial (Fin n × Fin n) k →+* R := eval₂Hom c fun i => P i.1 i.2
theorem w201548 {A : Type} [CommRing A] (φ : R →+* A) (c : k →+* R) (P : w427199 n R) (f) : φ (ev c P f) = ev (φ.comp c) (φ.mapMatrix P) f :=
  map_eval₂Hom _ _ φ f
theorem w695311 (g : w427199 n k) : (ev (.id k) g).mapMatrix (of fun i j => X (i, j)) = g := by ext; simp [ev]
theorem w194685 (g h : w427199 n k) : (ev (.id k) g).mapMatrix ((C : k →+* _).mapMatrix h) = h := by ext; simp [ev]
theorem w495300 [IsAlgClosed k] {S : Submonoid (w427199 n k)} (w136914 : S ≤ w813652 S) (𝔭 : Ideal (MvPolynomial (Fin n × Fin n) k)) [𝔭.IsPrime]
    (hS : ∀ A, A ∈ S ↔ ∀ f ∈ 𝔭, ev (.id k) A f = 0) {q : ℕ} (hq : 2 ≤ q) (e : θ * θ' = 1) (hF : ∀ g ∈ S, θ * g.map (· ^ q) * θ' ∈ S)
    (hg : g ∈ S) : ∃ h ∈ S, h * g = θ * h.map (· ^ q) * θ' := by
  let π := Ideal.Quotient.mkₐ k 𝔭
  let c := algebraMap k (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭)
  let x : w427199 n (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) := of fun i j => π (X (i, j))
  have e1 : ∀ (χ : (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) →ₐ[k] k) (y : w427199 n _) f, ev (.id k) (χ.toRingHom.mapMatrix y) f = χ (ev c y f) := fun χ y f =>
    ((w201548 χ.toRingHom c y f).trans (by rw [show χ.toRingHom.comp c = .id k from RingHom.ext χ.commutes])).symm
  have pt : ∀ χ : (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) →ₐ[k] k, χ.toRingHom.mapMatrix x ∈ S := fun χ => (hS _).2 fun f hf => (e1 χ x f).trans
    ((congrArg χ ((DFunLike.congr_fun (aeval_unique π).symm f).trans (Ideal.Quotient.eq_zero_iff_mem.2 hf))).trans (map_zero χ))
  have hd : IsUnit x.det := by_contra fun e => by
    obtain ⟨Q, w413276, w565278⟩ := exists_max_ideal_of_mem_nonunits e
    obtain ⟨χ, hχ⟩ := v950857 (k := k) Q w413276
    exact (isUnit_det_of_right_inverse (w136914 (pt χ)).choose_spec.2.1).ne_zero ((χ.toRingHom.map_det x).symm.trans ((hχ _).2 w565278))
  obtain ⟨y, hy⟩ : ∃ y, x * y = c.mapMatrix θ * x.map (· ^ q) * c.mapMatrix θ' := ⟨_, mul_nonsing_inv_cancel_left x _ hd⟩
  have hχ : ∀ χ : (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) →ₐ[k] k, χ.toRingHom.mapMatrix x * χ.toRingHom.mapMatrix y = θ * (χ.toRingHom.mapMatrix x).map (· ^ q) * θ' := fun χ => by
    rw [← map_mul, hy, map_mul, map_mul]
    exact congrArg₂ _ (congrArg₂ _ (Matrix.ext fun _ _ => χ.commutes _) (Matrix.ext fun i j => map_pow χ _ _)) (Matrix.ext fun _ _ => χ.commutes _)
  let φ := Ideal.Quotient.liftₐ 𝔭 (aeval fun i => y i.1 i.2) fun f hf => by
    refine Ideal.mem_bot.1 ((IsJacobsonRing.out inferInstance Ideal.isRadical_bot).le (Ideal.mem_sInf.2 fun {Q} hQ => ?_))
    obtain ⟨χ, h1⟩ := v950857 (k := k) Q hQ.2
    obtain ⟨r, r1, -, r2⟩ := w136914 (pt χ)
    have := mul_mem r1 (hF _ (pt χ))
    rw [← hχ, ← mul_assoc, r2, one_mul] at this
    exact (h1 _).1 ((e1 χ y f).symm.trans ((hS _).1 this f hf))
  have hφ : ∀ i j, φ (x i j) = y i j := fun i j => aeval_X _ (i, j)
  have hx : x.map (· ^ q) = c.mapMatrix θ' * (x * (y * c.mapMatrix θ)) := by
    rw [← mul_assoc x, hy, mul_assoc, ← map_mul, ← mul_assoc, ← mul_assoc, ← map_mul, mul_eq_one_comm.1 e, map_one, one_mul, mul_one]
  have hi : φ.toRingHom.IsIntegral := fun z => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective k 𝔭 z
    induction f using MvPolynomial.induction_on with
    | C c => exact ((φ.commutes c).trans (π.commutes c).symm) ▸ φ.toRingHom.isIntegralElem_map
    | add f g hf hg => rw [map_add]; exact hf.add _ hg
    | mul_X f i hf =>
      rw [map_mul]
      refine hf.mul _ (w253969 φ.toRingHom hq (fun j : Fin n × Fin n => x j.1 j.2)
        (fun a j => c (θ' j.1 a.1) * ∑ s, x a.2 s * c (θ s j.2)) (fun j => (congrFun₂ hx j.1 j.2).trans ?_) i)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, map_mul, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ, c, AlgHom.commutes,
        RingHom.mapMatrix_apply, map_apply, Finset.mul_sum _ _ (algebraMap k _ (θ' _ _)), ← Finset.mul_sum _ _ (x _ _)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, mul_left_comm]
  let ψ := Ideal.Quotient.liftₐ 𝔭 (aeval fun i => g i.1 i.2) ((hS _).1 hg)
  obtain ⟨Q, w413276, w565278⟩ := @Ideal.exists_ideal_over_maximal_of_isIntegral _ _ _ _ φ.toRingHom.toAlgebra
    (@Algebra.IsIntegral.mk _ _ _ _ φ.toRingHom.toAlgebra hi) (RingHom.ker ψ)
    (RingHom.ker_isMaximal_of_surjective ψ fun c => ⟨_, ψ.commutes c⟩) ((w381207 _ hi).le.trans bot_le)
  obtain ⟨χ, h1⟩ := v950857 (k := k) Q w413276
  refine ⟨_, pt χ, (congrArg _ (Matrix.ext fun i j => Eq.symm ?_)).trans (hχ χ)⟩
  have h2 : χ (φ (x i j - algebraMap k _ (g i j))) = 0 := (h1 _).2 (w565278.ge (RingHom.mem_ker.2 (by
    rw [map_sub, ψ.commutes, show ψ (x i j) = g i j from aeval_X _ (i, j)]
    exact sub_self _)))
  rwa [map_sub, map_sub, hφ, φ.commutes, χ.commutes, sub_eq_zero] at h2
theorem w570323 {O M : Type} [CommRing O] [IsLocalRing O] [IsAlgClosed (ResidueField O)] [AddCommGroup M] [Module O M] [IsNoetherian O M]
    (φ : M →+ M) {q : ℕ} (hq : 2 ≤ q) (z : ∀ a ∈ maximalIdeal O, ∀ v : M, a • v = 0) (s : ∀ (a : O) v, φ (a • v) = a ^ q • φ v) (y : M) :
    ∃ v, v + y = φ v := by
  obtain ⟨r, hr⟩ := monotone_stabilizes_iff_noetherian.2 ‹_› ⟨fun r => Submodule.span O ((fun i => φ^[i] y) '' (Finset.range r : Set ℕ)),
    fun a b e => Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 (Finset.range_mono e)))⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' O).1 ((hr _ r.le_succ).ge (Submodule.subset_span ⟨r, by simp, rfl⟩))
  let b : ℕ → Polynomial O := fun i => i.rec (-1) fun i p => (p + Polynomial.C (c i) * Polynomial.X) ^ q
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root ((b r - Polynomial.X).map (residue O)) fun e => by
    have := congrArg Polynomial.natDegree (sub_eq_iff_eq_add'.1 ((Polynomial.map_sub _).symm.trans (Polynomial.eq_C_of_degree_eq_zero e)))
    rw [Polynomial.map_X, Polynomial.natDegree_X_add_C] at this
    cases r with
    | zero => simp [b] at this
    | succ r =>
      rw [Polynomial.map_pow, Polynomial.natDegree_pow] at this
      have := Nat.eq_one_of_mul_eq_one_right this; omega
  obtain ⟨t, rfl⟩ := residue_surjective t
  have h1 := z _ ((residue_eq_zero_iff _).1 ((Polynomial.eval_map_apply _ _).symm.trans ht)) (φ^[r] y)
  have h2 := (Finset.sum_range_succ (fun i => (b i).eval t • φ^[i] y) r).symm.trans (Finset.sum_range_succ' _ r)
  rw [Polynomial.eval_sub, Polynomial.eval_X, sub_smul, sub_eq_zero] at h1
  refine ⟨∑ i ∈ Finset.range r, ((b i).eval t + t * c i) • φ^[i] y, ?_⟩
  rw [map_sum]
  simp only [s]
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hc, ← h1, h2]
  simp [b, Function.iterate_succ_apply', mul_comm t, -Function.iterate_succ]
theorem Std.o153732 (σ : Std H) {a} (h : 0 < H.wt a ⬝ᵥ 1) : 0 ≤ H.wt a :=
  (σ.base.2 a).resolve_right fun c => h.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
variable (γ : w753623 H k) (δ : w112899 H k) (μ : w141995 H k)
include γ δ μ
theorem w753623.w796445 (hm : w954675 H.L θ) (e : θ * θ' = 1) (p : θ ∈ w646443 H k Λ) (p' : θ ∈ w646443 H k (Λ : Set _)ᶜ) (hg : g ∈ G H Λ ⊤) : θ * g * θ' ∈ G H Λ ⊤ := by
  have e' := mul_eq_one_comm.1 e
  obtain ⟨u, u1, v, v1, w, h⟩ := γ.w826318 μ (v011509.w546576 γ.w739279) (hm.v308409 e) e' p p'
  obtain ⟨u', w780697, w991243, u4⟩ := γ.w086024 (w828747 u1)
  obtain ⟨v', v2, v3, w490815⟩ := γ.w086024 (w828747 v1)
  have e1 := v011509.w962140 (v011509.w962140 w991243 e') v3
  have e2 := mul_eq_one_comm.1 e1
  have w374330 : ∀ {a}, a ∈ G H Λ ⊤ → a ∈ w646443 H k Λ := fun a _ b => w294660 (γ.w484050 a).2 b (v011509.v674825 Λ)
  have := mul_mem (mul_mem (w828747 v1) (w847576 δ ((γ.w484050 v2).1.mul (hm.mul (γ.w484050 w780697).1)) e2 (h.v308409 e1) (w467540 (h.v308409 e1) e2) (fun b f => by
    obtain ⟨a, ha⟩ := v011509.w463425 e2 b
    exact not_not.1 (mt (h.v308409 e1 a b) ha) ▸ by_contra fun z => ha (w992252.1 (mul_mem (w374330 v2) (mul_mem p (w374330 w780697))) a b z f))
    (mul_mem (mul_mem (w828747 u1) hg) w780697))) v2
  simpa only [mul_assoc, ← mul_assoc v v', ← mul_assoc u' u, v3, u4, one_mul, mul_one] using this
theorem w753623.w994360 (hm : w954675 H.L g) (e : g * g' = 1) (hs : g ∈ w681938 H k Λ) (h1 : lead H 1 g ≠ 0) (h2 : ∀ j, lead H (Pi.single j 1) g ≠ 0) :
    g ∈ G H Λ ⊤ := by
  obtain ⟨u, u1, v, v1, m, m1, rfl, w066881⟩ := γ.w641148 hm e hs (w691202 e hs) h1.isUnit
  obtain ⟨m', w894543⟩ := m1.1.exists_right_inv
  have w258653 := mul_eq_one_comm.1 w894543
  have r := fun a b => v011509.w546576 (Λ := ⊤) γ.w739279 a b trivial
  obtain ⟨w, h⟩ := γ.v454453 μ m1.2 w894543 (w992252.2 fun a b p q => w066881 a b (by simpa [show H.wt b = 0 from q] using r a p))
    (γ.w065835 (S' := {0}ᶜ) (w954675.v308409 m1.2 w894543) w258653 (by simp) (w992252.2 fun a b p q => w066881 a b (Ne.symm (by simpa [show H.wt a = 0 from not_not.1 p] using r b q))))
  have q : ∀ j b, 0 ≤ H.wt b j → 0 ≤ w (H.wt b) j := fun j b f => by_contra fun t => h2 j (by
    rw [w075229 (Or.inr (w679883 (γ.w387128 (fun a _ c => show 0 ≤ H.wt a ⬝ᵥ Pi.single j 1 by simpa using γ.w739279.o153732 c.2 j) v1).2).2),
      w075229 (Or.inl (w679883 (γ.w387128 (fun a z c => show 0 ≤ H.wt a ⬝ᵥ -Pi.single j 1 by
        simpa using (γ.w739279.base.2 a).resolve_left (fun s => (v011509.w414510 s z).not_gt (by simpa using c.2)) j) u1).2).1),
      show lead H _ m = 0 from det_eq_zero_of_column_eq_zero ⟨b, by simpa using f⟩ fun a => h a b fun s => t (by simpa [s] using a.2),
      mul_zero, zero_mul])
  have d := (γ.w739279.w471465 (w467540 h w894543) (w467540 (h.v308409 w894543) w258653) (by
    rintro _ ⟨⟨b, rfl⟩, -, f⟩; exact Finset.sum_nonneg fun j _ => by simpa using q j b (γ.w739279.o153732 f j))).2.2
  have w247127 : ∀ j, w (Pi.single j 1) = Pi.single j 1 := fun j => by
    obtain ⟨b, hb⟩ := γ.w739279.base.1 j
    obtain ⟨a, ha⟩ := γ.w739279.w708573 ⟨b, hb⟩
    have z : ∀ i, i ≠ j → w (Pi.single j 1) i = 0 := fun i f =>
      le_antisymm (by simpa [ha] using q i a (by simp [ha, f])) (hb ▸ q i b (by simp [hb, f]))
    have := d (Pi.single j 1)
    rw [dotProduct, Finset.sum_eq_single j (fun i _ f => by simp [z i f]) (by simp)] at this
    exact funext fun i => (em (i = j)).elim (fun f => by simpa [f] using this) fun f => by simp [z i f, f]
  refine mul_mem (mul_mem (w828747 u1) (w202949 (δ.tor m1.2 w894543 (fun a b f => h a b fun s => f (sub_eq_zero.2 (s.trans ?_))) fun _ => trivial))) (w828747 v1)
  rw [pi_eq_sum_univ' (H.wt b), map_sum]
  simp only [map_zsmul, w247127]
theorem w753623.v417229 (h : ∀ f, (∀ a ∈ G H Λ ⊤, ev (.id k) a f = 0) → ev (.id k) g f = 0) : g ∈ G H Λ ⊤ := by
  have z : ∀ {M}, (∀ a ∈ G H Λ ⊤, (ev (.id k) a).mapMatrix M = (0 : w427199 n k)) → (ev (.id k) g).mapMatrix M = 0 := fun a =>
    Matrix.ext fun p q => h _ fun b c => congrFun₂ (a b c) p q
  have hm : w954675 H.L g := w033987 fun i => sub_eq_zero.1 (by
    rw [← w695311 g, ← w071569]; exact z fun a b => by rw [w071569, w695311, (γ.w484050 b).1, sub_self])
  have hs : g ∈ w681938 H k Λ := fun p q c => by simpa [ev] using h (X (p, q)) fun a b => by simpa [ev] using (γ.w484050 b).2 p q c
  obtain ⟨g', e⟩ : ∃ g', g' * g = 1 := ((isUnit_iff_isUnit_det _).2 (IsUnit.of_mul_eq_one g.det (sub_eq_zero.1 (by
    have := h ((of fun i j => X (i, j)).det * (of fun i j => X (i, j)).det - 1)
    simp only [map_sub, map_mul, map_one, RingHom.map_det, w695311] at this
    refine this fun a b => sub_eq_zero.2 (γ.w825663.mul_right_cancel ?_)
    rw [one_mul, mul_right_comm, ← det_transpose a, ← det_mul, det_transpose, ← det_mul, (γ.w484050 b).1.w825663 (γ.w086024 b).choose_spec.2.1])))).exists_left_inv
  have e' := mul_eq_one_comm.1 e
  have := mt (h (lead H 1 ((C : k →+* _).mapMatrix g' * of fun i j => X (i, j)) *
    ∏ j, lead H (Pi.single j 1) ((C : k →+* _).mapMatrix g' * of fun i j => X (i, j))))
  simp only [map_mul, map_prod, w765631, w695311, w194685, e, w881717, not_forall] at this
  obtain ⟨a, a1, a2⟩ := this (by simp)
  obtain ⟨a', a3, w560602, -⟩ := γ.w086024 a1
  obtain ⟨r, r1, r2, -⟩ := γ.w086024 (γ.w994360 δ μ ((hm.v308409 e').mul (γ.w484050 a1).1) (v011509.w962140 e w560602) (w680974 (w691202 e' hs) (γ.w484050 a1).2 (v011509.v674825 Λ))
    (left_ne_zero_of_mul a2) fun j => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul a2) j (Finset.mem_univ j))
  exact right_inv_eq_right_inv (mul_assoc g' a r ▸ r2) e ▸ mul_mem a1 r1
omit δ μ in
theorem w753623.v113605 [IsAlgClosed k] : (⨅ a ∈ G H Λ (⊤ : Subring k), RingHom.ker (ev (.id k) a)).IsPrime := by
  refine ⟨fun e => RingHom.ker_ne_top _ (top_le_iff.1 (e.ge.trans (iInf₂_le 1 (one_mem _)))), fun {f f'} h => by_contra fun z => ?_⟩
  simp only [Ideal.mem_iInf, RingHom.mem_ker, not_or, not_forall] at h z
  obtain ⟨⟨a, a1, a2⟩, b, w747348, w583709⟩ := z
  obtain ⟨a', a3, -, w560602⟩ := γ.w086024 a1
  obtain ⟨F, _, ι, O, B, j, c, s, -, p2, w042049, w182631, w682313⟩ := v899362 k
  obtain ⟨p, w087246, w105579, w358612⟩ := w001440 c (PowerSeries.constantCoeff.comp B.subtype) ((residue O).comp j) (s := s) (by simp [w042049]) w182631 w682313 γ.two (mul_mem w747348 a3)
  have i := IsFractionRing.injective B (FractionRing B)
  have n0 : ev ((algebraMap B (FractionRing B)).comp c) ((algebraMap B _).mapMatrix (p * c.mapMatrix a)) (f * f') ≠ 0 := by
    rw [← w201548, map_ne_zero_iff _ i, map_mul]
    refine mul_ne_zero (fun z => a2 ?_) fun z => w583709 ((((residue O).comp j).comp c).injective ?_)
    · have := congrArg (PowerSeries.constantCoeff.comp B.subtype) z
      rwa [w201548, map_mul, w105579, one_mul, v817012, RingHom.comp_assoc, p2, PowerSeries.constantCoeff_comp_C, map_zero] at this
    · have := congrArg ((residue O).comp j) z
      rw [w201548, map_mul, w358612, v817012, ← map_mul, mul_assoc, w560602, mul_one, map_zero] at this
      rwa [w201548, map_zero]
  obtain ⟨w, hw⟩ := n0.isUnit.exists_right_inv
  obtain ⟨A, c', χ, e1, e2, w247127, g, g1, g2⟩ := spec ((algebraMap B (FractionRing B)).comp c) γ.two
    (w558780 (algebraMap B _) (γ.map c).two (mul_mem w087246 (w558780 c γ.two a1))) w
  rw [g2, ← e1, ← w201548] at hw
  have := congrArg χ (Subtype.ext hw : ev c' g (f * f') * ⟨w, w247127⟩ = 1)
  rw [map_mul χ, w201548, e2, h _ (w558780 χ (γ.map c').two g1), zero_mul, map_one] at this
  exact zero_ne_one this
omit γ δ μ
theorem w723508 : w275654 := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := σ.w858857
  obtain ⟨c2, h2⟩ := w427502 (H := H)
  refine ⟨c1 + c2, by omega, fun Λ O _ _ _ _ _ τ q θ hq ok t1 aut w283160 g hg => ?_⟩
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
