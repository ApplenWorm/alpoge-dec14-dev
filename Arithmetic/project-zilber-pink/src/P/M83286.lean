import P.M99013
import P.M58032
import P.M58596
import P.M32929

set_option autoImplicit false
noncomputable section
namespace w175273.v074069.w811387
open Matrix w581521 w581521.L Module
open w810138 (v460876 v886128 w238469)
open w228282 (v602622)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem w502884 {G : ℕ} (𝔭 : w810138.Lie G) : ∃ (n : ℕ) (L : w148367 n) (ρ : w295602 n ℚ →ₗ[ℚ] v460876 G ℚ), Function.Injective ρ ∧
    (∀ A, A ∈ 𝔭 ↔ ∃ x, ρ x = A) ∧ (∀ x, (∃ b, x = w684624 b) ↔ ∃ B, ρ x = v886128 B) ∧ ∀ x y, ρ (ad L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := by
  let q : v460876 G ℤ →+* v460876 G ℚ := (Int.castRingHom ℚ).mapMatrix
  let M := (𝔭.toSubmodule.restrictScalars ℤ).comap q.toIntAlgHom.toLinearMap
  let b := finBasis ℤ M
  let T : M →ₗ[ℤ] M →ₗ[ℤ] M := .mk₂ ℤ (fun x y => ⟨x.1 * y.1 - y.1 * x.1, show q _ ∈ 𝔭 by
      rw [map_sub, map_mul, map_mul]; exact 𝔭.lie_mem x.2 y.2⟩) (fun _ _ _ => Subtype.ext (by simp [add_mul, mul_add]; abel))
    (fun _ _ _ => Subtype.ext (by simp [smul_sub, -zsmul_eq_mul])) (fun _ _ _ => Subtype.ext (by simp [add_mul, mul_add]; abel))
    fun _ _ _ => Subtype.ext (by simp [smul_sub, -zsmul_eq_mul])
  let L : w148367 _ := ⟨fun i => LinearMap.toMatrix b b (T (b i)), fun i j k => by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← Finsupp.neg_apply, ← map_neg]
    exact congrArg (b.repr · k) (Subtype.ext (neg_sub _ _).symm), fun i j => by
    simp only [LinearMap.toMatrix_apply, ← map_smul, ← map_sum, b.sum_repr, ← LinearMap.toMatrix_mul, ← map_sub]
    exact congrArg _ (LinearMap.ext fun z => Subtype.ext (by simp [T]; noncomm_ring))⟩
  let ρ := Fintype.linearCombination ℚ fun i => q (b i)
  have w425014 : ∀ x, ρ x = ∑ i, x i • q (b i) := Fintype.linearCombination_apply _ _
  have w744206 : ∀ m : M, ρ (w684624 (b.repr m)) = q m := fun m => by
    conv_rhs => rw [← b.sum_repr m, AddSubmonoidClass.coe_finset_sum, map_sum]
    exact (w425014 _).trans <| Finset.sum_congr rfl fun k _ => ((map_zsmul q (b.repr m k) (b k).1).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm).symm
  have w842588 : Function.Injective ρ := (injective_iff_map_eq_zero ρ).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (q.toIntAlgHom.toLinearMap ∘ₗ M.subtype) (LinearMap.ker_eq_bot.2
      ((Matrix.map_injective Int.cast_injective).comp Subtype.val_injective)))) x ((w425014 x).symm.trans e))
  have w470490 : ∀ x, ρ x ∈ 𝔭 := fun x => w425014 x ▸ sum_mem fun i _ => 𝔭.smul_mem _ (b i).2
  refine ⟨_, L, ρ, w842588, fun A => ⟨fun h => ?_, fun ⟨x, e⟩ => e ▸ w470490 x⟩, fun x => ⟨?_, fun ⟨B, e⟩ =>
    ⟨_, w842588 (e.trans (w744206 ⟨B, show v886128 B ∈ 𝔭 from e ▸ w470490 x⟩).symm)⟩⟩, fun x y => ?_⟩
  · obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i : _ × _ => A i.1 i.2
    choose B e using e
    have : q (of fun i j => B (i, j)) = (d.1 : ℚ) • A := Matrix.ext fun i j => (e (i, j)).trans (zsmul_eq_mul _ _)
    exact ⟨(d.1 : ℚ)⁻¹ • w684624 (b.repr ⟨_, show q _ ∈ 𝔭 from this ▸ 𝔭.smul_mem _ h⟩), by
      rw [map_smul, w744206, this, inv_smul_smul₀ (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d))]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (congrArg (ρ ∘ w684624) (b.equivFun.apply_symm_apply a).symm).trans (w744206 _)⟩
  · rw [w425014, w425014, w425014]
    refine w357368 _ (fun i j => ?_) x y
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (w744206 (T (b i) (b j))).symm.trans ((w425014 _).trans (Finset.sum_congr rfl fun k _ => by simp [L, w684624, LinearMap.toMatrix_apply]))
theorem w323419 (D : w063846) (f : w295602 D.n ℚ →ₗ[ℚ] ℚ) (h : ∀ x y, f (ad D.L ℚ x *ᵥ y) = 0) (x) : f x = 0 := by
  have u := (isUnit_iff_isUnit_det _).2 (w084195 (R := ℚ) D.mem).isUnit
  obtain ⟨z, e⟩ := mulVec_surjective_iff_isUnit.2 u fun j => f (Pi.single j 1)
  have k : ∀ x, f x = x ⬝ᵥ w825663 D.L ℚ *ᵥ z := fun x => by
    rw [e, LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun j _ => congrArg (x j * f ·) (funext fun i => by simp [Pi.single_apply, eq_comm])
  rw [k, w128633 (L := D.L) (x := z) D.mem (Matrix.ext_iff_mulVec.2 fun x => mulVec_injective_iff_isUnit.2 u
    (dotProduct_eq _ _ fun y => ?_)), mulVec_zero, dotProduct_zero]
  rw [dotProduct_comm, w605519, mulVec_neg, dotProduct_neg, ← w519622, ← k, h]; simp
theorem v252668 {n : ℕ} {P : w427199 n ℚ} (h : P * P = P) : 0 ≤ P.trace ∧ (P.trace = 0 → P = 0) := by
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [h]))).trace]
  exact ⟨Nat.cast_nonneg _, fun z => toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 (Nat.cast_eq_zero.1 z)))⟩
theorem w658416 {n : ℕ} {A : w427199 n ℚ} (h : A * A * A + (2 : ℚ) • A = (3 : ℚ) • (A * A)) (z : (A * A).trace = 0) : A * A = A := by
  have e := congrArg (· * A) h
  simp only [add_mul, smul_mul_assoc] at e
  have a := v252668 (P := (2 : ℚ) • A - A * A) (by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]; linear_combination (norm := module) e - h)
  have b := v252668 (P := (2 : ℚ)⁻¹ • (A * A - A)) (by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]; linear_combination (norm := module) (4 : ℚ)⁻¹ • (e + h))
  simp only [trace_sub, trace_smul, z, smul_eq_mul] at a b
  exact sub_eq_zero.1 ((smul_eq_zero.1 (b.2 (by linarith [a.1, b.1]))).resolve_left (by norm_num))
theorem w486563 (m1 : w228282.w819929) (w743280 : w228282.w008834) (sp : w234091.w833556) (g r) (𝔲 : w228282.Sub r) : ∃ (n : ℕ) (D : w194980 n) (ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ),
    Function.Injective ρ ∧ (∀ A, w228282.w155687 A ↔ ∃ x, ρ x = A) ∧ (∀ x, (∃ b, x = w684624 b) ↔ ∃ B, ρ x = v886128 B) ∧
      (∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) ∧ ρ D.w = -w228282.v599993 g r ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ w228282.v482476 g 𝔲 := by
  obtain ⟨e1, e2, w694113, -⟩ := m1 g r
  obtain ⟨-, ⟨𝔭, hp, -⟩, -⟩ := w743280 g r
  obtain ⟨n, L, ρ, w842588, w510753, it, w059037⟩ := w502884 𝔭
  obtain ⟨D, ϱ, _, -, s1, -, s2, -⟩ := sp g
  have s0 : w238469 (0 : v460876 g ℚ) := (s1 _).2 (zero_mem _)
  have li := fun t c c' a a' v v' S S' => (e1 ℚ c c' t a a' v v' S S').1
  have z0 : v602622 (0 : ℚ) 0 (0 : w228282.w772616 g r ℚ) 0 = 0 := by simpa using li 1 0 0 0 0 0 0 0 0
  have w942729 : ∀ (t c : ℚ) a (v : w228282.w772616 g r ℚ) S, t • v602622 c a v S = v602622 (t * c) (t • a) (t • v) (t • S) := fun t c a v S => by
    simpa [z0] using li t 0 c 0 a 0 v 0 S
  have ex : ∀ c a, w238469 a → ∃ x, ρ x = v602622 c a 0 0 := fun c a h =>
    (w510753 _).1 ((hp _).2 (((e2 ℚ _ c).2 ⟨a, 0, 0, h, isSymm_zero, rfl⟩).imp_right fun k => ⟨_, k⟩))
  have pa : ∀ x, ∃ c a v S, w238469 a ∧ ρ x = v602622 c a v S := fun x =>
    let ⟨h, c, k⟩ := (hp _).1 ((w510753 _).2 ⟨x, rfl⟩)
    let ⟨a, v, S, p, _, q⟩ := (e2 ℚ _ (-c)).1 ⟨h, by rwa [neg_neg]⟩
    ⟨_, a, v, S, p, q⟩
  obtain ⟨w, hw⟩ := ex (-1) 0 s0
  have w661122 : ∀ {x c a v S}, w238469 a → ρ x = v602622 c a v S → ρ (ad L ℚ w *ᵥ x) = v602622 0 0 v ((2 : ℚ) • S) := fun h e => by
    rw [w059037, hw, e, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 s0 h]; simp [w228282.w601501]
  have w144888 : ad L ℚ w * ad L ℚ w * ad L ℚ w + (2 : ℚ) • ad L ℚ w = (3 : ℚ) • (ad L ℚ w * ad L ℚ w) := Matrix.ext_iff_mulVec.2 fun x => w842588 (by
    obtain ⟨c, a, v, S, h, e⟩ := pa x
    rw [add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_add, map_smul, map_smul,
      w661122 s0 (w661122 s0 (w661122 h e)), w661122 s0 (w661122 h e), w661122 h e, li, w942729]
    congr 1 <;> first | module | simp)
  choose ψ hψ using fun z => ex 0 (ϱ z) ((s1 _).2 ⟨z, rfl⟩)
  have w450000 := w323419 D ⟨⟨fun z => ψ z ⬝ᵥ w825663 L ℚ *ᵥ w, fun z z' => by
      rw [← add_dotProduct, w842588 (show ρ (ψ (z + z')) = ρ (ψ z + ψ z') by simpa [hψ] using (li 1 0 0 (ϱ z) (ϱ z') 0 0 0 0).symm)]⟩, fun t z => by
      simp only [w842588 (show ρ (ψ (t • z)) = ρ (t • ψ z) by simp [hψ, w942729]), smul_dotProduct, RingHom.id_apply]⟩ fun z z' => by
    have h := fun z => (s1 _).2 ⟨z, rfl⟩
    show ψ _ ⬝ᵥ _ = 0
    rw [w842588 (show ρ (ψ _) = ρ (ad L ℚ (ψ z) *ᵥ ψ z') by
      rw [w059037, hψ, hψ, hψ, s2, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (h z) (h z')]; simp [w228282.w601501]), w519622, w605519,
      w842588 (show ρ (ad L ℚ w *ᵥ ψ z) = ρ 0 by rw [w661122 (h z) (hψ z), smul_zero, z0, map_zero])]
    simp
  refine ⟨n, ⟨L, w, (w228282.v482476 g 𝔲).toSubmodule.comap ρ, ?_, fun x p k s q => by_contra fun z => ?_, fun x p => w842588 ?_⟩, ρ, w842588,
    fun A => (hp A).symm.trans (w510753 A), it, w059037, by rw [hw, w228282.v599993, ← neg_one_smul ℚ (v602622 _ _ _ _), w942729]; simp, fun _ => Iff.rfl⟩
  · rw [← one_add_one_eq_two]
    simp only [mul_sub, sub_mul, mul_add, mul_one]
    linear_combination (norm := module) w144888
  · replace p : ad L ℚ w *ᵥ x = 0 := p.trans (by simp)
    replace q : ad L ℚ w *ᵥ s = (2 : ℚ) • s := q
    obtain ⟨c, a, v, S, h, e⟩ := pa x
    obtain ⟨-, -, rfl, i⟩ := (e1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((w661122 h e).symm.trans (by rw [p, map_zero, ← z0]))
    obtain rfl := (smul_eq_zero.1 i).resolve_left two_ne_zero
    obtain ⟨y, rfl⟩ := (s1 a).1 h
    obtain ⟨c', a', v, S, h', e'⟩ := pa s
    have f := w661122 h' e'
    have f' := w661122 s0 f
    rw [q, mulVec_smul, map_smul, f, w942729] at f'
    obtain rfl : v = 0 := by linear_combination (norm := module) ((e1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 f').2.2.1
    rw [w842588 (show ρ x = ρ (ψ y + -c • w) by rw [map_add, map_smul, hψ, hw, li, e]; simp), add_dotProduct, show ψ y ⬝ᵥ _ = 0 from w450000 y,
      zero_add, smul_dotProduct, smul_eq_zero, neg_eq_zero, w891079] at k
    refine z ((smul_eq_zero.1 (k.elim (fun k => w842588 ?_) fun k => ?_)).resolve_left (two_ne_zero' ℚ))
    · rw [← mulVec_smul, ← q, w059037, e, f, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 h s0, k]; simp [w228282.w601501, z0]
    · have := congrArg (· *ᵥ s) (w658416 w144888 k)
      simp only [← mulVec_mulVec, q, mulVec_smul] at this
      rw [← mulVec_smul, show (2 : ℚ) • s = 0 by linear_combination (norm := module) this, mulVec_zero]
  · obtain ⟨S, -, e⟩ := (w694113 𝔲 _).1 p
    exact (w661122 s0 e).trans (by rw [map_smul, e, w942729]; simp)

end w175273.v074069.w811387
