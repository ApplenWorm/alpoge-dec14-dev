import P.M34427
import P.M84066
import P.M95707

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.w529457
open Matrix NumberField Module L w608183.w123324 B Filter Topology
open w692049 (w793557 w277309 w962158 v080436 v155653)
open E (w870640 w767836 v734540 w202300 w415104 w370804)
open w209888 hiding v921748 v893965 w565168
open w209888.R (w445133 w671160 w405602 w121806 w210872 w190160 w451526 w342161 w768982 w420481)
open w608183 (Val w779333 v921748 w972854)
open w581521.LT (w512442 w953561 w894268)
open w926680 (w871141)
open scoped IntermediateField
open w608183 (w789840 v071449 w943200)
section
variable {n n' : ℕ} {a b : Type}
theorem w834116 {ι : Type} [Fintype ι] {z : ι → ℂ} (h : ∀ i, IsAlgebraic ℚ (z i)) : ∃ N : ℕ, 0 < N ∧ w914793 ((N : ℂ) • z) := by
  choose d d0 d1 using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (h i)).exists_integral_multiple
  refine ⟨(∏ i, d i).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), fun i => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have := (d1 i).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this
theorem w986056 {N : ℕ} {z : ℂ} (o : 0 < N) (h : IsIntegral ℤ (N * z)) : IsAlgebraic ℚ z :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (.of_mul (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 o.ne')) (isAlgebraic_natCast N) h.isAlgebraic)
theorem w255256 {M N : ℕ} {z : ℂ} (c : M.Coprime N) (p : IsIntegral ℤ (M * z)) (q : IsIntegral ℤ (N * z)) : IsIntegral ℤ z := by
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 c
  convert (p.smul u).add (q.smul w) using 1
  have := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at this
  rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← add_mul, this, one_mul]
theorem w889659 [Fintype b] {M N : ℕ} {A : Matrix a b ℂ} {x : b → ℂ} (p : w789840 M A) (q : w914793 ((N : ℂ) • x)) :
    w914793 (((M * N : ℕ) : ℂ) • A *ᵥ x) := fun i => by
  rw [Nat.cast_mul, mul_smul, ← mulVec_smul, ← smul_mulVec]
  exact IsIntegral.sum _ fun j _ => (p i j).mul (q j)
theorem w646014 (A : w427199 n ℤ) : w789840 1 (w871141 (w277309 A)) := fun i j => by simpa [w871141, w277309] using isIntegral_intCast (R := ℤ) (B := ℂ) (A i j)
theorem w170087 (w322294 : w608183.w210422) (v : Val ℂ) {M N : ℕ} {x : a → ℂ} (p : w914793 ((M : ℂ) • x)) (d : M ∣ N) (o : 0 < N) : w608183.v080436 v (v.ν N)⁻¹ x := fun i => by
  obtain ⟨c, rfl⟩ := d
  rw [← mul_one (_)⁻¹, le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 o.ne')), ← map_mul, Nat.cast_mul, mul_right_comm]
  exact (w322294 3).2.1 v _ ((p i).mul (isIntegral_natCast c))
open Polynomial in
theorem v252668 {δ : w427199 n ℚ} (s : (minpoly ℚ δ).Separable) : ∃ N : ℕ, 0 < N ∧ ∀ π ∈ Algebra.adjoin ℂ {w871141 δ}, π * π = π → w789840 N π := by
  classical
  have w097175 := minpoly.monic (Matrix.isIntegral (w871141 δ))
  have w269440 : minpoly ℂ (w871141 δ) ∣ (minpoly ℚ δ).map (algebraMap ℚ ℂ) := minpoly.dvd _ _ (by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  generalize hT : (minpoly ℂ (w871141 δ)).roots.toFinset = T
  have w022064 : ∀ z ∈ T, ∀ {P}, minpoly ℂ (w871141 δ) ∣ P → P.eval z = 0 := fun z m P d =>
    (isRoot_of_mem_roots (Multiset.mem_toFinset.1 (hT ▸ m))).dvd d
  let 𝔸 := algebraicClosure ℚ ℂ
  have al : ∀ z ∈ T, z ∈ 𝔸 := fun z m => mem_algebraicClosure_iff.2 ⟨_, s.ne_zero, (eval_map_algebraMap _ z).symm.trans (w022064 z m w269440)⟩
  let 𝓜 := 𝔸.toSubfield.toSubring.matrix.comap (aeval (w871141 δ) : ℂ[X] →ₐ[ℂ] _).toRingHom
  have c : ∀ z ∈ 𝔸, C z ∈ 𝓜 := fun z m i j => by
    show aeval (w871141 δ) (C z) i j ∈ 𝔸
    rw [aeval_C, algebraMap_matrix_apply]
    split_ifs
    exacts [m, zero_mem _]
  obtain ⟨N, o, h⟩ := w834116 (z := fun i : T × _ × _ => aeval (w871141 δ) (Lagrange.basis T id i.1) i.2.1 i.2.2) fun i =>
    mem_algebraicClosure_iff.1 (𝓜.prod_mem (fun z m => have := al z (Finset.mem_of_mem_erase m)
      mul_mem (c _ (inv_mem (sub_mem (al _ i.1.2) this))) (sub_mem (fun a b => Set.mem_of_eq_of_mem (congrFun₂ (aeval_X (R := ℂ) (w871141 δ)) a b)
        (SubfieldClass.ratCast_mem 𝔸 _)) (c _ this))) _ _)
  refine ⟨N, o, fun π m e i j => ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl⟩ := m
  change aeval _ P * aeval _ P = aeval _ P at e
  change IsIntegral ℤ (N * aeval (w871141 δ) P i j)
  rw [← aeval_modByMonic_eq_self_of_root (p := P) (minpoly.aeval ℂ (w871141 δ))] at e ⊢
  rw [Lagrange.eq_interpolate (s := T) (v := id) (f := P %ₘ _) (Set.injOn_id _) ((degree_modByMonic_lt _ w097175).trans_eq (by
    rw [← hT, Multiset.toFinset_card_of_nodup (nodup_roots (s.map.of_dvd w269440)), IsAlgClosed.card_roots_eq_natDegree, degree_eq_natDegree w097175.ne_zero])),
    Lagrange.interpolate_apply, map_sum, Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun z m => ?_
  have := w022064 z m (minpoly.dvd _ _ ((map_sub _ _ _).trans (sub_eq_zero.2 ((map_mul _ _ _).trans e))))
  rw [eval_sub, eval_mul, sub_eq_zero] at this
  rw [map_mul, aeval_C, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  exact IsIntegral.mul ((IsIdempotentElem.iff_eq_zero_or_one.1 this).elim (· ▸ isIntegral_zero) (· ▸ isIntegral_one)) (h (⟨z, m⟩, i, j))
variable {ψ : Matrix (Fin n') (Fin n) ℂ} {e : w427199 n ℂ}
theorem w067874 (h : ∀ a, ψ *ᵥ a = 0 → e *ᵥ a = 0) (p : ∀ i j, IsAlgebraic ℚ (ψ i j)) (q : ∀ i j, IsAlgebraic ℚ (e i j)) :
    ∃ (X : Matrix (Fin n) (Fin n') ℂ) (N : ℕ), X * ψ = e ∧ 0 < N ∧ w789840 N X := by
  obtain ⟨f, hf⟩ := ψ.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, rfl⟩ := f.exists_extend
  have k : e * LinearMap.toMatrix' g * ψ = e := ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, LinearMap.toMatrix'_mulVec]
    exact h _ ((mulVec_sub _ _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hf ⟨_, a, rfl⟩))))
  generalize e * LinearMap.toMatrix' g = X at k
  let 𝔸 := algebraicClosure ℚ ℂ
  obtain ⟨φ, u⟩ := (Algebra.linearMap 𝔸 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  obtain ⟨N, o, z⟩ := w834116 (z := fun i : _ × _ => φ (X i.1 i.2)) fun i => mem_algebraicClosure_iff.1 (φ _).2
  refine ⟨X.map fun x => φ x, N, Matrix.ext fun i j => ?_, o, fun i j => z (i, j)⟩
  refine Eq.trans ?_ (congrArg Subtype.val (LinearMap.congr_fun u ⟨_, mem_algebraicClosure_iff.2 (q i j)⟩))
  show _ = (φ (e i j) : ℂ)
  rw [← k, mul_apply, mul_apply, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [mul_comm, mul_comm (X i x)]
    exact (congrArg Subtype.val (φ.map_smul ⟨_, mem_algebraicClosure_iff.2 (p x j)⟩ (X i x))).symm
theorem w873529 (v : Val ℂ) (N : ℕ) : v.ν N ≤ 1 := v.w173738.apply_natCast_le_one (by simp) (by simp)
theorem w596958 {v : Val ℂ} {W G π : w427199 n ℂ} {π' : w427199 n' ℂ} {u} {d : ℕ} {r s : ℝ} (h : ψ * W * π = π' * (ψ * W)) (s1 : 1 ≤ s) (w575353 : 0 ≤ r)
    (o : s * (r * (s * s)) ≤ 1) (a : w779333 v s ψ) (b : w779333 v s π) (c : w779333 v r (W - G)) (f : w779333 v 1 ((d : ℂ) • π')) (p : w608183.v080436 v s u)
    (q : w608183.v080436 v 1 (ψ *ᵥ G *ᵥ u)) : w608183.v080436 v 1 ((d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u) := by
  have s0 := one_pos.le.trans s1
  have t : ∀ {u}, w608183.v080436 v (s * s) u → w608183.v080436 v 1 (ψ *ᵥ (W - G) *ᵥ u) := fun p i =>
    (a.v821038 (c.v821038 p w575353 (by positivity)) s0 (by positivity) i).trans o
  have k : ψ *ᵥ W *ᵥ π *ᵥ u = π' *ᵥ ψ *ᵥ W *ᵥ u := by simp only [mulVec_mulVec, ← Matrix.mul_assoc, h]
  rw [show (d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u = ((d : ℂ) • π') *ᵥ (ψ *ᵥ G *ᵥ u + ψ *ᵥ (W - G) *ᵥ u) + -(d : ℂ) • ψ *ᵥ (W - G) *ᵥ π *ᵥ u by
    rw [sub_mulVec, sub_mulVec, mulVec_sub, mulVec_sub, add_sub_cancel, smul_mulVec, k]; module]
  refine w608183.v080436.add (one_mul (1 : ℝ) ▸ f.v821038 (q.add (t fun i => (p i).trans (le_mul_of_one_le_left s0 s1))) one_pos.le one_pos.le) fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, v.ν.map_neg]
  exact (mul_le_of_le_one_left (v.ν.nonneg _) (w873529 v d)).trans (t (b.v821038 p s0 s0) i)
variable {l : ℕ} [Fact l.Prime] {L : w148367 n} {L' : w148367 n'}
theorem w258742 (κ : ℚ_[l] →+* ℂ) {p : ℕ} {w W} (h : w119390 p w W) (o : ∀ j, v080436 p (3 * l ^ j))
    (c : ∀ M, v080436 p M → Commute (w871141 (w277309 (w M).1)) e) : Commute (W.map κ) e := by
  have t : ∀ {A B : w427199 n ℂ}, Commute A e → (∀ i j, B i j = A i j) → Commute B e := fun a b => Matrix.ext b ▸ a
  let V : Submodule ℚ_[l] (w427199 n ℚ_[l]) := ⟨⟨⟨{A | Commute (A.map κ) e}, fun a b => t (a.add_left b) fun _ _ => map_add κ _ _⟩,
    t (.zero_left e) fun _ _ => map_zero κ⟩, fun c A a => t (a.smul_left (κ c)) fun _ _ => map_mul κ _ _⟩
  refine V.closed_of_finiteDimensional.mem_of_tendsto (x := W) (b := atTop) (f := fun j => v734540 (w277309 (w (3 * l ^ j)).1)) (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))) (.of_forall fun j => t (c _ (o j)) fun _ _ => map_ratCast κ _)
  simpa [norm_sub_rev] using (h _ (o j) a b).trans (w709720 (dvd_mul_left _ _))
theorem w444859 {g : w427199 n ℚ_[l]} {g' : w427199 n' ℚ_[l]} (p : ∃ A, w435135 L g A) (q : ∃ A, w435135 L' g' A) {m : ℕ} (o : 0 < m) :
    ∃ A A', w435135 L g A ∧ w435135 L' g' A' ∧ ∀ (β : Matrix _ _ ℚ_[l]) a, (∀ j, g' ^ (m * j) *ᵥ β *ᵥ a = β *ᵥ g ^ (m * j) *ᵥ a) →
      ad L' ℚ_[l] A' *ᵥ β *ᵥ a = β *ᵥ ad L ℚ_[l] A *ᵥ a := by
  obtain ⟨⟨A, i, i0, p⟩, A', j, w271445, q⟩ := And.intro p q
  have p := w518254 (h := g ^ i) (by simpa only [← pow_mul] using p) (m * j)
  have q := w518254 (h := g' ^ j) (by simpa only [← pow_mul] using q) (m * i)
  simp only [← pow_mul, ← mul_assoc, ← w758509] at p q
  refine ⟨_, _, ⟨_, by positivity, p⟩, ⟨_, by positivity, q⟩, fun β a h => tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp q) (Tendsto.congr (fun k => ?_)
      (((continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)).tendsto _).comp p))⟩
  simp only [Function.comp, id, smul_mulVec, mulVec_smul, sub_mulVec, mulVec_sub, one_mulVec]
  rw [show j * m * i * l ^ k = m * (i * j * l ^ k) by ring, h, show i * m * j * l ^ k = m * (i * j * l ^ k) by ring]
end
open w608183.w760293 (inj w855738 w681340)
open w209888.R (w569572 w392876)
section
variable {D : w063846} {U 𝔱 : w508236 D.n} {y x : w295602 D.n ℝ}
theorem w706476 (w485162 : F.w814132) (t : D.v970510 U y) (u : U ≤ D.v804134 y) : w831843 D.L (D.v804134 y) ≤ w831843 D.L U := fun a p => by
  have b : D.v804134 y ≤ w831843 D.L U := sInf_le ⟨fun x p x' q => w344644.2 fun b r => by
    rw [w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (w344644.1 p _ (w344644.1 q b r)) (w344644.1 q _ (w344644.1 p b r)), w990276.2 fun φ => w344644.2
      ((w209888.R.w842896.1 t.1).2.2 φ)⟩
  refine w344644.2 (((w485162 D U y).2 t).2.1.ge.trans (Submodule.span_le (p := U.comap (mulVecLin _)).2 ?_))
  rintro _ ⟨x, q, x', r, rfl⟩
  have := add_mem (w344644.1 (b (w344644.1 p x (u q))) x' r) (neg_mem (w344644.1 (b (w344644.1 p x' (u r))) x q))
  rwa [← w605519, ← v511422] at this
theorem w110854 {α β : w427199 D.n ℚ} (p : D.Hom D α) (q : D.Hom D β) : D.Hom D (α * β) := ⟨w954675.mul p.1 q.1, fun y h =>
  Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) (w932100 α β)).trans (mulVec_mulVec _ _ _).symm) (p.2 _ (q.2 y h))⟩
theorem w296908 {A A' : w427199 D.n ℤ} {δ : w427199 D.n ℚ} {N : ℕ} (h : D.Hom D (w277309 A)) (h' : D.Hom D (w277309 A')) (e : w277309 A * w277309 A' = 1)
    (t : D.w668408 𝔱 x ∧ D.w481399 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) (d : w962158 N δ) {w123008 δ'} (p : 𝔱.map (w277309 A).mulVecLin = w123008)
    (q : w277309 A * δ * w277309 A' = δ') : minpoly ℚ δ' = minpoly ℚ δ ∧ (D.w668408 w123008 (w343542 (w277309 A) *ᵥ x) ∧ D.w481399 w123008 = w123008 ∧ ∀ a, a ∈ w123008 ↔ δ' *ᵥ a = a) ∧
      w962158 N δ' ∧ finrank ℚ 𝔱 = finrank ℚ w123008 := by
  subst p q
  obtain ⟨w314287, d0, P, Q, hP, hQ⟩ := d
  have z : ∀ X, w277309 (A * X * A') = w277309 A * w277309 X * w277309 A' := fun X => (w608183.w977758.w865032 ℚ _ _).trans (congrArg (· * _) (w608183.w977758.w865032 ℚ _ _))
  generalize w277309 A = g, w277309 A' = g' at *
  have e' := mul_eq_one_comm.1 e
  have v : ∀ b, g *ᵥ g' *ᵥ b = b := fun b => by rw [mulVec_mulVec, e, one_mulVec]
  have v' : ∀ b, g' *ᵥ g *ᵥ b = b := fun b => by rw [mulVec_mulVec, e', one_mulVec]
  have m : ∀ b, b ∈ 𝔱.map g.mulVecLin ↔ g' *ᵥ b ∈ 𝔱 := fun b => ⟨fun ⟨c, u, f⟩ => f ▸ Set.mem_of_eq_of_mem (v' c) u, fun u => ⟨_, u, v b⟩⟩
  have j : Function.Injective g.mulVec := Function.LeftInverse.injective v'
  refine ⟨minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv ℚ _ (ConjAct.toConjAct (⟨g, g', e, e'⟩ : (w427199 _ ℚ)ˣ))) δ,
    ⟨⟨h.2 x t.1.1, fun a u b w => (m _).2 (w954675.w059037 h'.1 a b ▸ t.1.2.1 _ ((m a).1 u) _ ((m b).1 w)), (w211200 g).ge ⟨x, t.1.2.2, rfl⟩⟩,
    Submodule.ext fun b => ⟨fun u => (m b).2 (t.2.1.le (w860166.2 fun z w => j ?_)), fun u => w860166.2 fun z w => ?_⟩, fun b => ?_⟩,
    ⟨w314287, by rwa [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul], _, _, (z P).trans ?_, (z Q).trans ?_⟩,
    (Submodule.equivMapOfInjective g.mulVecLin j 𝔱).finrank_eq⟩
  · rw [w954675.w059037 h.1, v, mulVec_zero]; exact w860166.1 u _ ⟨z, w, rfl⟩
  · rw [← v (_ *ᵥ b), w954675.w059037 h'.1, w860166.1 (t.2.1.ge ((m b).1 u)) _ ((m z).1 w), mulVec_zero]
  · rw [m, t.2.2, ← j.eq_iff, v, mulVec_mulVec, mulVec_mulVec]
  · rw [hP, mul_smul_comm, smul_mul_assoc]
  · rw [hQ, mul_smul_comm, smul_mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv e, inv_eq_right_inv e', mul_assoc]
theorem w658554 {n : ℕ} {A : w427199 n ℂ} {z} : z ∈ spectrum ℂ A ↔ ∃ b ≠ 0, z • b = A *ᵥ b := by
  simp only [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff, sub_mulVec,
    Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero]
theorem w403806 (wf : v855993) {e K} (s : w608183.w943200 D.L e) (c : w661643 D.L e (w368920 e 𝔱)) (f : w890150 D.L e (w368920 e 𝔱) K) {g : w427199 D.n ℚ} (h : w954675 D.L g)
    (o : IsUnit (w871141 g)) (k : Commute (w871141 g) e) : w346320 D K e (𝔱.map g.mulVecLin) := fun ν m₀ e1 w095620 sp a u₀ => by
  have on := (w121806 (W := 𝔱.map g.mulVecLin) (S := (v015092 𝔱).map (w871141 g).mulVecLin)).2 fun _ ⟨a, u, e⟩ => e ▸ ⟨_, w451526 u, w342161 g a⟩
  have j := mulVec_injective_iff_isUnit.2 o
  obtain ⟨⟨ν, m, rfl⟩, a, u, rfl⟩ := And.intro (on m₀) (on u₀)
  have t : ∀ b, e *ᵥ w871141 g *ᵥ b = w871141 g *ᵥ e *ᵥ b := fun b => by rw [mulVec_mulVec, mulVec_mulVec, k.eq]
  replace e1 : e *ᵥ ν = ν := j ((t ν).symm.trans e1)
  have n : ν ∈ v728589 D.L e (w368920 e 𝔱) := ⟨⟨ν, m, e1⟩, fun z hz => by
    obtain ⟨b, w277002, q⟩ := w658554.1 hz
    by_cases w : e *ᵥ b = 0
    · rw [← mulVec_mulVec, w, mulVec_zero] at q
      exact ⟨0, ((smul_eq_zero.1 q).resolve_right w277002).trans Rat.cast_zero.symm⟩
    refine sp z (w658554.2 ⟨w871141 g *ᵥ e *ᵥ b, fun r => w (j (r.trans (mulVec_zero _).symm)),
      Eq.trans ?_ ((w883293 (Rat.castHom ℂ) h).w059037 _ _)⟩)
    rw [← mulVec_smul, ← mulVec_smul, q, mulVec_mulVec b, ← mul_assoc, ← s.2.2.1 ν e1, mul_assoc, s.1, ← mulVec_mulVec]; rfl⟩
  obtain ⟨_, w⟩ := wf D.n
  refine Set.mem_of_eq_of_mem (t a) (Submodule.mem_comap (f := (w871141 g).mulVecLin).1 (Submodule.span_le.2 ?_
    ((w D.L e _ (w084195 D.mem) s c).2.1 ν n.1 (fun r => w095620 (r.symm ▸ map_zero _)) ⟨a, u, rfl⟩)))
  rintro _ ⟨ω, hω, rfl⟩
  obtain ⟨τ, t1, -, t2⟩ := f ω hω
  have := t2 ν n
  rw [one_mulVec, one_mulVec] at this
  exact Submodule.subset_span ⟨τ, w183225.1 t1, ((w768982 τ _ ν).trans (by rw [w420481, this]; rfl)).symm⟩
end
theorem v651521 {S : w911996} (lv : F.w249175) (w485162 : F.w814132) (w305675 : w829697) (val : w026662) (w665164 : w413910) (log : w938007) (wf : v855993) (ta : w878625) (w883369 : w792789) (w481204 : w775030)
    (gen : w802107) (w322294 : w608183.w210422) : w901768 S := fun w374330 ty D' D => by
  refine ⟨1, ?_⟩
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex w731930 ev ⟨w042049, r₀, γ, c, f, δ₁, mk, w265582, -, w582664, w392221, -⟩ w338389 w706241 m0 H M w234606
  rw [ev] at mk
  rw [pow_one]
  have w410407 := gp.w336717.1.1
  obtain ⟨w942729, ae, ce, -, w802353, ge⟩ := (w481204 D U y w410407).2.2 e w731930.fac.1
  obtain ⟨_, w902116⟩ := gen D
  obtain ⟨g1, -, g2, w731638⟩ := w902116 y U t B gp (ty D U y gp.w336717.1).1
  have w130284 : D.w481399 𝔱 = 𝔱 := Submodule.ext fun b => w860166.trans (w265582.tor.2.1 b).symm
  obtain ⟨N, w652317, w807418⟩ := w265582.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N w265582.tor.1 w130284 w265582.reg.1 w807418 w265582.tor.2.2
  obtain ⟨⟨w816339⟩, w133764, -⟩ := w883369 D U y e 𝔱 _ _ _ _ w410407 w731930.fac.1 T (w582664.trans (sup_le_sup_left inf_le_left _))
  clear w902116 tt T
  have w603763 := w681340 w731930 w410407.1.2.1 (w569572 w485162 w410407) (w569572 w485162 ex.1)
  have hw : ∀ γ ∈ D.w499190 3, D.Hom D (w277309 γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have w364621 : ∀ M, v080436 p M → Commute (w871141 (w277309 (w M).1)) e := fun M u => ge _ (w265582.w555095 M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.w107538 _).comap (w277309 (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, w780697, rfl⟩
      exact Submodule.subset_span ⟨_, (w392221 M u).2 a u1, _, (w392221 M u).2 b w780697, w954675.w059037 (hw _ (w265582.w555095 M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : v921748 l), l ≠ p → ∃ W : w427199 D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, v080436 p M → w779333 u.toVal (u.ν M) (W - w871141 (w277309 (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {w871141 δ}, π * π = π →
        ∃ π' : w427199 D'.n ℂ, w779333 u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := w665164 D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ w042049 mk w265582 l lp
    have w553964 := log _ _ l _ ⟨_, D.mem⟩ (w488808 R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := w444859 w553964.1 (log _ _ l _ ⟨_, D'.mem⟩ (w488808 R' l σ)).1 m0
    obtain ⟨id, w510753⟩ := w706241.2 l u A' lp a2
    replace w510753 := w510753 U' ex
    have cm := w258742 u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 w042049.ne).mul_left ((cp l lp).pow_left j)⟩) w364621
    have hm := w883293 u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, w831843 D.L (D.v804134 y) ≤ w831843 D.L V → u.κ ∘ A ∈ w831843 D.L (v015092 V) := fun h => w426852.2 (Submodule.span_mono (Set.image_mono h)
      (w426852.1 (w344644.2 (w600122 u.κ A ▸ w684524 (v959090 (v104270 R mk) (w374330 D _ y γ _ mk (w958473 w410407.1.1)) u.κ) (w437417 u.κ (w553964.2 A a1).1)))))
    have w747348 : ∀ a ∈ v015092 U, ad D'.L ℂ (u.κ ∘ A') *ᵥ w871141 β *ᵥ a = w871141 β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (w121806 (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (w871141 β).mulVecLin).eqLocus ((w871141 β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (w693447 β) (w827376 a) fun j => (congrArg (_ *ᵥ ·) (w608183.w123324.v337269 (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [w608183.w123324.v337269, w600122, w672745, show (w693447 β).map u.κ = w871141 β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have w583709 : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := w802353.ge ⟨z, rfl⟩
      have w570428 := ce _ (n0 (w173502 w485162 w410407 gp.w336717.1.2.1))
      rw [← w855738 w731930.psi.1 q, w731930.psi.2 a h, mulVec_mulVec, ((w481204 D' U' y' ex.1).2.2 e' w731930.fac.2).2.2.1 _ w510753.1, ← mulVec_mulVec, w747348 a h,
        ← w731930.psi.2 _ (w344644.1 (n0 (w706476 w485162 w410407 gp.w336717.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact w855738 w731930.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← w570428, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (w305675 _ _ D.L D'.L _ w816339 e e' (ψ * W.map u.κ) (w871141 δ) _ (w084195 D.mem)
      ⟨w942729, w603763.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (w344644.2 (w190160 (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, w582664 u, b, le_sup_left (a := v657442 D U) v, rfl⟩)) s hs)), (w121806 (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (w342161 δ a).trans (congrArg _ ((w265582.tor.2.2 a).1 h))) hs, w510753.2.2 _ (w731930.fac.2.2.2.prop.2.1 (w603763.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (w883293 (Rat.castHom ℂ) w265582.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← w154936 u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, w731930.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), w603763.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, w603763.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine w583709 _ ((mulVec_mulVec _ _ _).trans (w210872 (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← w672745 u.κ, ← w608183.w123324.v337269]
    exact (w942966 _).2 (w616516 a1 (fx a h))
  obtain ⟨N₁, n1, w617143⟩ := v252668 w265582.sep.1
  obtain ⟨N₂, w570428, _, w020316⟩ := w392876 w485162 w410407 ex.1 w731930 1
  rw [one_pow, mul_one] at w020316
  obtain ⟨X, N₃, hX, w074350, w209388⟩ := w067874 (inj w603763) (fun i j => w986056 w570428 (w020316 i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, w717726⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have w335936 := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have w872806 : v080436 p (M * M₁) := ⟨mul_pos w234606.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), w234606.2.1.mul_right _, w234606.2.2.mul_left w335936⟩
  obtain ⟨hg, cg, st, w392221, lc⟩ := And.intro (w265582.w555095 _ w872806).1 (And.intro (w364621 _ w872806) (And.intro (w265582.step _ w872806) (And.intro (w392221 _ w872806).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ w872806))))))
  clear loc w364621
  generalize w (M * M₁) = g at *
  have e1 : w277309 g.1 * w277309 g⁻¹.1 = 1 := (w619373 g).1
  have mm : ∀ A B : w427199 D.n ℚ, w871141 (A * B) = w871141 A * w871141 B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have w694113 : w871141 (w277309 g.1) * w871141 (w277309 g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have w924294 := IsUnit.of_mul_eq_one _ w694113
  obtain ⟨mp, t1, t2, w823203⟩ := w296908 (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨w265582.tor.1, w130284, w265582.tor.2.2⟩ w807418 rfl rfl
  have w743629 : 𝔱.map (w277309 g.1).mulVecLin ≤ v657442 D U ⊔ w525304 D U t := Submodule.map_le_iff_le_comap.2 fun a h => w392221 a (w582664 h)
  rw [← v286093.w555126] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨w110854 (w110854 (hw _ hg) w265582.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ w823203 ▸ w265582.sep⟩,
    w731638 _ ⟨t1.1.1, g1.1.2.1, w156905.2 w743629 t1.1.2.2⟩, w743629⟩, ⟨d, by omega, w706241.1, j, fun π hπ e2 a w276667 i => ?_⟩,
    w403806 wf w942729 w133764 w338389 (hw _ hg).1 w924294 cg, w405602 st.2 (by omega) (dvd_mul_right _ _), w405602 st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := w449865 (W := w871141 (w277309 g.1)) (𝒜 := Algebra.adjoin ℂ {w871141 δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 w694113, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := w924294.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have w872534 := w889659 (w646014 g⁻¹.1) (w889659 (N := 1) w209388 (by rwa [Nat.cast_one, one_smul]))
  have w174531 := hn ▸ w889659 w020316 (w889659 (w646014 g.1) (w889659 (w617143 π₀ h0 e0) w872534)) i
  have w450000 : w871141 (w277309 g.1) *ᵥ w871141 (w277309 g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, w694113, one_mulVec, mulVec_mulVec, hX]
  generalize w871141 (w277309 g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, w871141 (w277309 g.1) = G at w872534 w174531 w450000 sc w924294 cg lc
  have w456038 : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (w322294 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u w042049.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, w731930.psi.1])
    have r : e * π * e = e * π := w924294.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact w855738 w731930.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, w450000, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', w481483⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (w986056 n0 w174531)) fun l _ u lp => by
    obtain ⟨W, -, -, w962180, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, w717726, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (w873529 u.toVal _) (u.ν.nonneg _)
    refine w596958 q ((one_le_inv₀ s0).2 (w873529 u.toVal _)) (u.ν.nonneg _) ?_ (fun i => w170087 w322294 _ (w020316 i) ⟨_, hn⟩ n0)
      (fun i => w170087 w322294 _ (w617143 π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) w962180 a1 (w170087 w322294 _ w872534 ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (w322294 3).2.1 _ _ (by rw [w450000, mulVec_mulVec, w731930.psi.1]; exact w276667 i)) i
    field_simp
    exact s1
  rw [w456038]
  simp only [Pi.smul_apply, smul_eq_mul] at w174531 w481483 ⊢
  refine w255256 (w335936.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul w174531 using 1
    have := congrArg (Nat.cast : ℕ → ℂ) w717726
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul w481483 using 1
    push_cast
    ring
end w581521.w248003.w529457
