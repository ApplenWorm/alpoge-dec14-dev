import P.M47962
import P.M75895
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing
variable {ρ : Fin l → ℤ} {Λ : v574918 l} {S : Set (Fin l → ℤ)} {g g' t u : w427199 n R} {y h d : w295602 n R}

theorem w958999 {B L K : Type} [CommRing B] [Field L] [Field K] (ψ : B →+* L) (s : Function.Surjective ψ) (β : B →+* K)
    (i : Function.Injective β) : ∃ (O : ValuationSubring K) (β' : B →+* O) (lam : L →+* ResidueField O),
      (∀ b, (β' b : K) = β b) ∧ ∀ b, lam (ψ b) = residue O (β' b) := by
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring ((RingHom.ker ψ).map β.rangeRestrict) fun e => by
    obtain ⟨b, w747348, w583709⟩ := (Ideal.mem_map_iff_of_surjective _ β.rangeRestrict_surjective).1 ((Ideal.eq_top_iff_one _).1 e)
    obtain rfl := i ((congrArg Subtype.val w583709).trans (map_one β).symm)
    exact one_ne_zero ((map_one ψ).symm.trans w747348)
  exact ⟨O, β.codRestrict O fun b => h1 ⟨b, rfl⟩, ψ.liftOfSurjective s ⟨(residue O).comp (β.codRestrict O fun b => h1 ⟨b, rfl⟩), fun b e =>
    (residue_eq_zero_iff _).2 (O.coe_mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ e, rfl⟩))⟩, fun _ => rfl,
    fun b => ψ.liftOfRightInverse_comp_apply _ _ _ b⟩
theorem w942703 {K : Type} [Field K] {O : ValuationSubring K} (δ : w112899 H O) {g : w427199 n K} (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ w938593 H Λ ⊤ 1, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ (⊤ : Subring O), O.subtype.mapMatrix k = t * u * g := by
  obtain ⟨u, a, t, b, _, c, rfl⟩ := v011509.w112899.w451289 (O := O) δ (v011509.w546576 δ.w739279) hg
  obtain ⟨k, w456038, rfl⟩ := v011509.w036939 (A := O.toSubring) δ.two c
  obtain ⟨u', u1, -, w780697⟩ := (δ.map O.subtype).w340419 a
  obtain ⟨t', t1, -, t2⟩ := w296321 b
  exact ⟨u', u1, t', t1, k, w456038, by rw [← mul_assoc, v011509.w962140 t2 w780697, one_mul]; rfl⟩
theorem w911020 (hg : g ∈ G H Λ ⊤) : ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A := by
  classical
  exact v011509.w838960 (P := fun g => ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A)
    (fun u _ => ⟨Finset.univ.image (fun k => (u k).1) ∪ Finset.univ.image fun k => (u k)⁻¹.1, fun A e =>
      w202949 (v011509.w468405.2 ⟨u, fun k => ⟨e (by simp), e (by simp)⟩, rfl⟩)⟩) (fun i a b c _ => ⟨{c}, fun A e => w808477 a b (e (by simp))⟩)
    (fun a b ⟨s, c⟩ ⟨t, d⟩ => ⟨s ∪ t, fun A e => mul_mem (c A fun _ f => e (by simp [f])) (d A fun _ f => e (by simp [f]))⟩) hg
theorem v779970 (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Nontrivial B] [Algebra k B] [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal B
  let _ := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k Q)⟩
theorem spec {k κ : Type} [Field k] [IsAlgClosed k] [Field κ] (lam : k →+* κ) (h2 : IsUnit (2 : k)) {g : w427199 n κ} (hg : g ∈ G H Λ ⊤) (z : κ) :
    ∃ (A : Subring κ) (c : k →+* A) (χ : A →+* k), A.subtype.comp c = lam ∧ χ.comp c = .id k ∧ z ∈ A ∧
      ∃ g₀ ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix g₀ := by
  classical
  obtain ⟨s, hs⟩ := w911020 hg
  let _ := lam.toAlgebra
  let B := Algebra.adjoin k (↑(insert z s) : Set κ)
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset _)
  obtain ⟨χ⟩ := v779970 k B
  exact ⟨B.toSubring, algebraMap k B, χ.toRingHom, rfl, RingHom.ext χ.commutes, Algebra.subset_adjoin (by simp),
    v011509.w036939 (map_ofNat (algebraMap k B) 2 ▸ h2.map (algebraMap k B) : IsUnit (2 : B)) (hs _ fun _ a => Algebra.subset_adjoin (by simp [a]))⟩
open PowerSeries in
theorem v899362 (k : Type) [Field k] : ∃ (F : Type) (_ : Field F) (ι : k⟦X⟧ →+* F) (O : ValuationSubring F) (B : Subring k⟦X⟧) (j : B →+* O)
    (c : k →+* B) (s : B), O.subtype.comp j = ι.comp B.subtype ∧ B.subtype.comp c = C ∧ s.1 = X ∧ residue O (j s) = 1 ∧
      ∀ r : B, IsUnit (constantCoeff r.1) → IsUnit (residue O (j r)) → IsUnit r := by
  have i := IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)
  obtain ⟨O, β, lam, h1, h2⟩ := w958999 (Polynomial.evalRingHom (1 : k)) (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)
    ((algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).comp Polynomial.coeToPowerSeries.ringHom) (i.comp (Polynomial.coe_injective k))
  have m : ∀ p : Polynomial k, (p : k⟦X⟧) ∈ O.toSubring.comap (algebraMap _ _) := fun p => (h1 p ▸ (β p).2 : _ ∈ O)
  refine ⟨_, _, algebraMap _ _, O, O.toSubring.comap (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)), ((algebraMap k⟦X⟧ _).comp (Subring.subtype _)).codRestrict O
    fun r => Subring.mem_comap.1 r.2,
    (C : k →+* k⟦X⟧).codRestrict _ fun a => Polynomial.coe_C a ▸ m _, ⟨_, m Polynomial.X⟩, rfl, rfl, Polynomial.coe_X,
    (congrArg _ (Subtype.ext (h1 _).symm)).trans ((h2 _).symm.trans (by simp)), fun r a b => ?_⟩
  obtain ⟨p, hp⟩ := (isUnit_iff_constantCoeff.2 a).exists_right_inv
  obtain ⟨q, hq⟩ := (isUnit_of_map_unit _ _ b).exists_left_inv
  have : (q : FractionRing k⟦X⟧) = algebraMap _ _ p :=
    left_inv_eq_right_inv (a := algebraMap k⟦X⟧ _ r.1) (congrArg Subtype.val hq) (by rw [← map_mul, hp, map_one])
  exact IsUnit.of_mul_eq_one ⟨p, Subring.mem_comap.2 (this ▸ q.2)⟩ (Subtype.ext hp)
theorem w001440 {B k₀ k₁ : Type} [CommRing B] [CommRing k₀] [CommRing k₁] (c : R →+* B) (e₀ : B →+* k₀) (e₁ : B →+* k₁) {s : B}
    (h0 : e₀ s = 0) (h1 : e₁ s = 1) (hu : ∀ r, IsUnit (e₀ r) → IsUnit (e₁ r) → IsUnit r) (h2 : IsUnit (2 : R)) (hg : g ∈ G H Λ ⊤) :
    ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g := by
  have t2 : IsUnit (2 : B) := map_ofNat c 2 ▸ h2.map c
  let M : Submonoid (w427199 n R) := ⟨⟨{g | ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g},
    fun ⟨_, a, b, d⟩ ⟨_, a', b', d'⟩ => ⟨_, mul_mem a a', by rw [map_mul, b, b', one_mul], by rw [map_mul, map_mul, d, d']⟩⟩,
    1, one_mem _, map_one _, by rw [map_one, map_one]⟩
  refine (sup_le (w935568 fun ν u _ _ => ?_) (w185369 fun i a b z _ => ⟨_, w808477 a b (a := s * c z) trivial, ?_, ?_⟩) : _ ≤ M) hg
  · obtain ⟨v, w573381⟩ := hu (1 + s * (c u - 1)) (by simp [h0]) (by simpa [h1] using (u.isUnit.map c).map e₁)
    exact ⟨_, w202949 (w553200 ν (u := v) trivial trivial), by rw [w956639, ← w880083 (H := H) ν]; exact congrArg _ (Units.ext (by simp [w573381, h0])),
      by rw [w956639, w956639]; exact congrArg _ (Units.ext (by simp [w573381, h1]))⟩
  · rw [w124579 _ t2, map_mul, h0, zero_mul, v757584]
  · rw [w124579 _ t2, w124579 _ h2, map_mul, h1, one_mul]; rfl
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem w026011 (g : w427199 n R) (y : w295602 n R) : φ.mapMatrix g *ᵥ (φ ∘ y) = φ ∘ (g *ᵥ y) := funext fun i => (φ.map_mulVec g y i).symm
theorem v525775 (a : y ∈ w617979 H R S) : φ ∘ y ∈ w617979 H R' S := fun i b => by simp [a i b]
theorem w724969 (i : Function.Injective φ) (a : φ ∘ y ∈ w617979 H R' S) : y ∈ w617979 H R S := fun j b => i ((a j b).trans (map_zero φ).symm)
theorem w600122 (y : w295602 n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' (φ ∘ y) := by ext; simp [ad, Matrix.sum_apply]
theorem w401351 (a : g ∈ w681938 H R S) : φ.mapMatrix g ∈ w681938 H R' S := fun i j b => by simp [a i j b]
theorem w923666 (i : Function.Injective φ) (a : φ.mapMatrix g ∈ w681938 H R' S) : g ∈ w681938 H R S :=
  fun p q b => i ((a p q b).trans (map_zero φ).symm)
variable (H) in
def w924499 (k g : w427199 n R) : Prop := ∃ k', k * k' = 1 ∧ k * g * k' ∈ w681938 H R (w915899 (l := l) 1)
theorem w924499.map (a : w924499 H t g) : w924499 H (φ.mapMatrix t) (φ.mapMatrix g) :=
  let ⟨k, b, c⟩ := a; ⟨φ.mapMatrix k, by rw [← map_mul, b, map_one], by rw [← map_mul, ← map_mul]; exact w401351 φ c⟩
theorem w924499.v663963 (i : Function.Injective φ) (e : t * u = 1) (a : w924499 H (φ.mapMatrix t) (φ.mapMatrix g)) : w924499 H t g :=
  let ⟨k, b, c⟩ := a
  ⟨u, e, w923666 φ i (by rwa [map_mul, map_mul, right_inv_eq_right_inv (by rw [← map_mul, e, map_one] : _ * φ.mapMatrix u = 1) b])⟩
end
theorem w753623.w389817 [IsLocalRing R] (γ : w753623 H R) (δ : w112899 H R) (hg : g ∈ G H Λ ⊤) (e : g ∈ w681938 H R (w915899 (l := l) 1)) : ∃ t ∈ T H ⊤, ∃ u ∈ w938593 H Λ ⊤ 1, g = t * u := by
  obtain ⟨u, a, v, b, m, c, rfl⟩ := γ.w497964 δ hg (w952275 (γ.w086024 hg).choose_spec.2.1 (Or.inr (w679883 e).2))
  replace c := v011509.w486795 (v011509.w546576 γ.w739279) c
  obtain ⟨v', v1, v2, -⟩ := γ.w340419 b
  obtain ⟨m', m1, w066881, -⟩ := w296321 c
  have := w680974 e (w680974 (γ.w140362 v1) (w424003 (w915899 (l := l) 1) m1).2 fun _ a _ b => add_mem a b) fun _ a _ b => add_mem a b
  rw [mul_assoc u, mul_assoc u, v011509.w962140 w066881 v2, mul_one] at this
  exact ⟨m, c, v, b, by rw [γ.v220620 a (by rwa [neg_neg]), one_mul]⟩
theorem w161820.w225992 (γ : w161820 H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ w617979 H R {0}) (hy : y - h ∈ w617979 H R (v836415 Λ ρ 0)) :
    ∃ u ∈ w938593 H Λ ⊤ ρ, ∃ z ∈ w617979 H R (v836415 Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y = h + z := by
  have : ∀ k, ∃ u ∈ w938593 H Λ ⊤ ρ, ∃ z ∈ w617979 H R (v836415 Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y - (h + z) ∈ w617979 H R (v836415 Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 0, zero_mem _, fun _ _ => rfl, by rwa [one_mulVec, add_zero]⟩
    | succ k ih =>
      obtain ⟨u, u1, z, w617143, w020316, w780697⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + z + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at w780697
      have w579066 : w ∈ w617979 H R (v836415 Λ ρ 0) := fun a b => w780697 a fun c => b ⟨c.1, (Int.natCast_nonneg k).trans_lt c.2⟩
      have e0 : (fun a => Ring.inverse (d a) * w a) ∈ w617979 H R (v836415 Λ ρ k) := fun a b => mul_eq_zero_of_right _ (w780697 a b)
      obtain ⟨t, t1, t2⟩ := γ.w342103 e0
      refine ⟨_, mul_mem t1 u1, z + (w - diagonal d *ᵥ fun a => Ring.inverse (d a) * w a), fun a b => by simp [mulVec_diagonal, w617143 a b, w579066 a b],
        fun a b => by simp [mulVec_diagonal, w020316 a b, Ring.mul_inverse_cancel_left _ _ b], ?_⟩
      convert add_mem (w294660 t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (w294660 (add_mem (w502688 t2 k.le_succ) (w257354 e0)) (add_mem w617143 w579066) fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ v836415 Λ ρ (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_add_cancel, sub_mulVec _ (ad _ _ _), w605519, hd]
      simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ρ).toNat
  obtain ⟨u, a, z, b, c, e⟩ := this k
  exact ⟨u, a, z, b, c, sub_eq_zero.1 (funext fun b => e b fun c => by have := c.2; have := hk b; omega)⟩
theorem w161820.w975872 {k : Type} [Field k] (γ : w161820 H k) {t u : w427199 n k} (ht : t ∈ T H ⊤) (hu : u ∈ w938593 H Λ ⊤ ρ) :
    ∃ v ∈ w938593 H Λ ⊤ ρ, ∃ u' ∈ w938593 H Λ ⊤ ρ, v * (t * u) = t * u' * v ∧ t * u' = u' * t := by
  obtain ⟨t', t1, t2, w823203⟩ := w296321 ht
  obtain ⟨z, -, rfl⟩ := v011509.w468405.1 t1
  let Λ' : v574918 l := Λ ⊓ (AddMonoidHom.mk' (fun v => Additive.ofMul (v011509.v157470 z v)) fun a b => congrArg _ (v011509.w679042 z a b)).ker
  have cm : ∀ e ∈ w938593 H Λ' ⊤ ρ, t * e = e * t := fun e a => by
    have : v011509.w150603 H z * e = e * v011509.w150603 H z := Matrix.ext fun p q => by
      rw [v011509.w150603, diagonal_mul, mul_diagonal, mul_comm]
      exact (em (H.wt p - H.wt q ∈ Λ')).elim (fun c => by rw [← sub_add_cancel (H.wt p) (H.wt q), v011509.w679042, show v011509.v157470 z _ = 1 from c.2, one_mul])
        fun c => by rw [(γ.w484050 (w828747 a)).2 p q c, zero_mul, zero_mul]
    rw [← mul_one (t * e), ← w823203, mul_assoc, ← mul_assoc e, ← this, ← mul_assoc, ← mul_assoc, t2, one_mul]
  have le : w938593 H Λ' (⊤ : Subring k) ρ ≤ w938593 H Λ ⊤ ρ := w341660 fun _ _ a => ⟨a.1.1, a.2⟩
  have : ∀ j, ∃ v ∈ w938593 H Λ ⊤ ρ, ∃ u₁ ∈ w938593 H Λ ⊤ ρ, ∃ u₀ ∈ w938593 H Λ' ⊤ ρ, v * (t * u) = t * u₁ * v ∧ u₁ - u₀ ∈ w681938 H k (v836415 Λ ρ j) := fun j => by
    induction j with
    | zero => exact ⟨1, one_mem _, u, hu, 1, one_mem _, by simp, (γ.w171840.1 hu).2⟩
    | succ j ih =>
      obtain ⟨v, v1, p, p1, q, w087246, e, f⟩ := ih
      have L : ∀ {a b y}, b ∈ w938593 H Λ ⊤ ρ → y ∈ w617979 H k (v836415 Λ ρ j) → a - 1 - ad H.L k y ∈ w681938 H k (v836415 Λ ρ (j + 1)) →
          a * b - b - ad H.L k y ∈ w681938 H k (v836415 Λ ρ (j + 1)) ∧ b * a - b - ad H.L k y ∈ w681938 H k (v836415 Λ ρ (j + 1)) := fun {a b y} h1 h2 h3 => by
        have h4 := add_mem (w502688 h3 j.le_succ) (w257354 h2)
        exact ⟨by convert add_mem h3 (w502688 (w159407 (v011509.v674825 Λ) h4 (γ.w171840.1 h1).2) (by omega)) using 1; noncomm_ring,
          by convert add_mem h3 (w502688 (w159407 (v011509.v674825 Λ) (γ.w171840.1 h1).2 h4) (by omega)) using 1; noncomm_ring⟩
      obtain ⟨q', w105579, w358612, w862949⟩ := γ.w340419 (le w087246)
      obtain ⟨y, w223984, y2⟩ := w551769 γ (M := q' * p - 1) (by rw [add_sub_cancel]; exact (γ.w171840.1 (mul_mem w105579 p1)).1) (by
        convert add_mem f (w502688 (w159407 (v011509.v674825 Λ) (γ.w171840.1 w105579).2 f) (by omega)) using 1
        rw [sub_mul, one_mul, add_sub_cancel, mul_sub, w862949])
      replace w223984 : y ∈ w617979 H k (v836415 Λ ρ j) := fun _ => γ.v928440 w223984
      obtain ⟨y₀, a1, a2, a3⟩ := w376211 (H := H) Λ' y
      obtain ⟨r, r1, r2⟩ := γ.w342103 (Λ := Λ') (ν := ρ) (k := j) (y := y₀) fun a b =>
        (em (H.wt a ∈ Λ')).elim (fun c => a3 _ w223984 a fun s => b ⟨c, s.2⟩) (a1 a)
      have w305028 : (fun a => ((v011509.v157470 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) ∈ w617979 H k (v836415 Λ ρ j) := fun a b =>
        mul_eq_zero_of_right _ (sub_mem (a3 _ w223984) w223984 a b)
      have w449444 : v011509.w150603 H z *ᵥ (fun a => ((v011509.v157470 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) =
          (fun a => ((v011509.v157470 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) + (y₀ - y) := funext fun a => by
        rw [v011509.w150603, mulVec_diagonal, Pi.add_apply, ← sub_eq_iff_eq_add', ← sub_one_mul]
        by_cases c : (y₀ - y) a = 0
        · rw [c, mul_zero, mul_zero]
        exact mul_inv_cancel_left₀ (fun s => c (a2 a (not_not.2 ⟨by_contra fun b => c (sub_mem (a3 _ w223984) w223984 a fun s => b s.1),
          (Units.ext (sub_eq_zero.1 s) : v011509.v157470 z _ = 1)⟩))) _
      generalize (fun a => ((v011509.v157470 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) = η at w305028 w449444
      obtain ⟨s, s1, s2⟩ := γ.w342103 w305028
      obtain ⟨s', w624511, -, w886459⟩ := γ.w340419 s1
      have w247127 := γ.w225675 (Λ' := ⊥) (by simp) (w202949 t1) (w202949 ht) w823203 s1
      have n1 := mul_mem (mul_mem w247127 p1) w624511
      refine ⟨_, mul_mem s1 v1, _, n1, _, mul_mem w087246 r1, by
        simp only [mul_assoc, e, ← mul_assoc s', w886459, ← mul_assoc t (v011509.w150603 H z), t2, one_mul], ?_⟩
      convert sub_mem (add_mem (sub_mem (L (a := v011509.w150603 H z * s * t) p1 (add_mem w305028 (sub_mem (a3 _ w223984) w223984)) ?_).1 (L n1 w305028 s2).2) (L (le w087246) w223984 y2).2)
        (L (le w087246) (a3 _ w223984) (w005267 r2 fun _ a => ⟨a.1.1, a.2⟩)).2 using 1
      · rw [mul_assoc _ s', w886459, mul_one, ← mul_assoc q, w358612, one_mul, w512220, w550753]; abel
      rw [← w449444, (v011509.w713257 z).w819044 w823203, ← w823203, ← sub_mul, ← sub_mul, ← mul_sub_one, ← mul_sub]
      exact w680974 (w680974 (w424003 ⊥ t1).2 s2 (by rintro _ rfl v a; rwa [zero_add])) (w424003 ⊥ ht).2 (by rintro v a _ rfl; rwa [add_zero])
  obtain ⟨j, hj⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, a, p, b, q, c, e, f⟩ := this j
  obtain rfl : p = q := sub_eq_zero.1 (Matrix.ext fun a b => f a b fun c => c.2.not_ge (Int.toNat_le.1 (hj (a, b))))
  exact ⟨v, a, p, b, e, cm p c⟩
theorem w161820.w577893 [Nontrivial R] (γ : w161820 H R) (h : g ∈ w219913 H R Λ) : g ∈ N H Λ ⊤ :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.v345744 hj e⟩⟩

end w581521.w476069
