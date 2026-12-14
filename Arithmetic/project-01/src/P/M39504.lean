import P.M94713
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

noncomputable section
namespace w675311.F.w263788
open MvPolynomial
open Matrix hiding map
variable {N : ℕ}

section
variable {A B : Type} [CommRing A] [CommRing B]
def v957874 (a : Fin N → A) : v288669 N A := ∑ j, C (a j) * X j
theorem w195761 (i : Fin N) : (1 : Matrix (Fin N) (Fin N) A) i = Pi.single i 1 := _root_.funext fun j => by rw [one_apply, Pi.single_apply, if_congr eq_comm rfl rfl]
theorem w591182 (a : Fin N → A) : (v957874 a).IsHomogeneous 1 := .sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j
theorem w411955 (a b : Fin N → A) : v957874 (a + b) = v957874 a + v957874 b := by simp [v957874, add_mul, Finset.sum_add_distrib]
theorem w336226 (c : A) (a : Fin N → A) : v957874 (c • a) = C c * v957874 a := by simp [v957874, Finset.mul_sum, mul_assoc]
theorem w317746 (l : Fin N) : v957874 (Pi.single l (1 : A)) = X l := by simp [v957874, Pi.single_apply, apply_ite C]
theorem w678866 (φ : A →+* B) (a : Fin N → A) : map φ (v957874 a) = v957874 fun i => φ (a i) := by simp [v957874]
theorem w675439 (a : Fin N → A) (i : Fin N) : eval (Pi.single i 1) (v957874 a) = a i := by simp [v957874, Pi.single_apply]
theorem w756811 (H : Matrix (Fin N) (Fin N) A) (a : Fin N → A) : aeval (fun i => v957874 (H i)) (v957874 a) = v957874 (a ᵥ* H) := by
  simp only [v957874, map_sum, map_mul, algHom_C, algebraMap_eq, aeval_X, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem w672386 {a : v288669 N A} {e : ℕ} (h : a.IsHomogeneous e) (m : ℕ) (f : v288669 N A) : homogeneousComponent (e + m) (a * f) = a * homogeneousComponent m f := by
  induction f using induction_on' with
  | monomial d c =>
    rw [homogeneousComponent_of_mem (h.mul (isHomogeneous_monomial c rfl)), homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    simp only [add_right_inj, mul_ite, mul_zero]
  | add p q u v => rw [mul_add, map_add, map_add, mul_add, u, v]
theorem w428092 (φ : A →+* B) (m : ℕ) (f : v288669 N A) : map φ (homogeneousComponent m f) = homogeneousComponent m (map φ f) := MvPolynomial.ext _ _ fun d => by
  simp only [coeff_map, coeff_homogeneousComponent, apply_ite φ, map_zero]
theorem w547274 {f : v288669 N A} {m : ℕ} (h : f.IsHomogeneous m) : homogeneousComponent m f = f := (homogeneousComponent_of_mem h).trans (if_pos rfl)
theorem v037707 (g : GL (Fin N) A) {I : Ideal (v288669 N A)} {f : v288669 N A} (h : f ∈ move g I) : aeval (fun i => v957874 ((g⁻¹).val i)) f ∈ I := by
  rw [move] at h
  refine Ideal.mem_comap.1 ((Ideal.span_le (I := I.comap (aeval fun i => v957874 ((g⁻¹).val i) : v288669 N A →ₐ[A] v288669 N A))).2 ?_ h)
  rintro _ ⟨p, m, rfl⟩
  have e : (aeval fun i => v957874 ((g⁻¹).val i) : v288669 N A →ₐ[A] v288669 N A).comp (aeval fun i => v957874 (g.val i)) = AlgHom.id A _ := algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, w756811, show g.val i ᵥ* (g⁻¹).val = Pi.single i 1 from (congrFun g.mul_inv i).trans (w195761 i), w317746, AlgHom.id_apply]
  have e2 := DFunLike.congr_fun e p
  rw [AlgHom.comp_apply, AlgHom.id_apply] at e2
  rw [SetLike.mem_coe, Ideal.mem_comap, show w341306.subst g.val p = aeval (fun i => v957874 (g.val i)) p by simp only [w341306.subst, v957874], e2]
  exact m
end

variable {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (v288669 N K))
def w682062 (m : ℕ) (F : v288669 N K) : Prop := ∀ l, ∃ (e : ℕ) (f : v288669 N O), f.IsHomogeneous (e + m) ∧ X l ^ e * F - map O.subtype f ∈ I
variable {O I}
theorem w682062.v376620 {m : ℕ} {f : v288669 N O} (h : f.IsHomogeneous m) : w682062 O I m (map O.subtype f) := fun _ => ⟨0, f, by rwa [zero_add], by simp⟩
theorem w682062.add {m : ℕ} {F G : v288669 N K} (a : w682062 O I m F) (b : w682062 O I m G) : w682062 O I m (F + G) := fun l => by
  obtain ⟨e, f, p, q⟩ := a l
  obtain ⟨e', f', p', q'⟩ := b l
  refine ⟨e + e', X l ^ e' * f + X l ^ e * f', .add (by convert (isHomogeneous_X_pow l e').mul p using 1; ring) (by convert (isHomogeneous_X_pow l e).mul p' using 1; ring), ?_⟩
  convert I.add_mem (I.mul_mem_left (X l ^ e') q) (I.mul_mem_left (X l ^ e) q') using 1
  simp only [map_add, map_mul, map_pow, map_X]
  ring
theorem w682062.mul {m m' : ℕ} {F G : v288669 N K} (a : w682062 O I m F) (b : w682062 O I m' G) : w682062 O I (m + m') (F * G) := fun l => by
  obtain ⟨e, f, p, q⟩ := a l
  obtain ⟨e', f', p', q'⟩ := b l
  refine ⟨e + e', f * f', by convert p.mul p' using 1; ring, ?_⟩
  convert I.add_mem (I.mul_mem_left (X l ^ e' * G) q) (I.mul_mem_left (map O.subtype f) q') using 1
  rw [map_mul]
  ring
theorem w682062.C (c : O) : w682062 O I 0 (C c.1) := (map_C O.subtype c : map O.subtype (MvPolynomial.C c : v288669 N O) = _) ▸ w682062.v376620 (isHomogeneous_C _ c)
theorem w682062.v665726 (m : ℕ) : w682062 O I m 0 := by simpa using w682062.v376620 (I := I) (isHomogeneous_zero (Fin N) O m)
theorem w682062.comp {y : Fin N → v288669 N K} (h : ∀ i, (y i).IsHomogeneous 1 ∧ w682062 O I 1 (y i)) (m : ℕ) (f : v288669 N O) : w682062 O I m (homogeneousComponent m (aeval y (map O.subtype f))) := by
  let S : Submonoid (v288669 N K) := ⟨⟨{F | ∃ m, F.IsHomogeneous m ∧ w682062 O I m F}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, b.mul d⟩⟩, 0, isHomogeneous_one _ _, w682062.C 1⟩
  induction f using induction_on' with
  | monomial d c =>
    obtain ⟨k, a, b⟩ : aeval y (map O.subtype (monomial d c)) ∈ S := by
      rw [map_monomial, aeval_monomial]
      exact S.mul_mem ⟨0, isHomogeneous_C _ _, w682062.C c⟩ (S.prod_mem fun i _ => S.pow_mem ⟨1, h i⟩ _)
    rw [homogeneousComponent_of_mem a]
    split_ifs with z
    exacts [z ▸ b, .v665726 m]
  | add p q u v => rw [map_add, map_add, map_add]; exact u.add v

theorem v804236 {π : O} (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) {f : v288669 N O} (h : f ∈ I.comap (map O.subtype) ⊔ Ideal.span {C π}) (m : ℕ) :
    ∃ j c, map O.subtype j ∈ I ∧ j.IsHomogeneous m ∧ homogeneousComponent m f = j + C π * c := by
  obtain ⟨j, a, _, b, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 b
  exact ⟨_, _, by rw [w428092]; exact hom _ a m, homogeneousComponent_isHomogeneous m j, by rw [map_add, homogeneousComponent_C_mul]⟩

theorem bound [IsDiscreteValuationRing O] {π : O} (pi : Irreducible π) (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) (w110838 : ∀ f ∈ I, f.IsHomogeneous 1 → f = 0) {l : Fin N} {j₀ : ℕ}
    (w662402 : ∀ (f : v288669 N O) (e j : ℕ), f.IsHomogeneous 1 → f ∉ I.comap (map O.subtype) ⊔ Ideal.span {C π} → X l ^ e * f ∈ I.comap (map O.subtype) ⊔ Ideal.span {C π ^ j} → j ≤ j₀)
    {a : Fin N → K} (h : w682062 O I 1 (v957874 a)) (i : Fin N) : π.1 ^ j₀ * a i ∈ O := by
  haveI : Nonempty (Fin N) := ⟨i⟩
  obtain ⟨k, w382937⟩ := Finite.exists_max fun i => O.valuation (a i)
  choose b hb using fun i => (O.valuation_le_iff _ _).1 (w382937 i)
  by_cases z : a k ∈ O
  · exact mul_mem (pow_mem π.2 _) (hb i ▸ mul_mem (b i).2 z)
  have a0 : a k ≠ 0 := fun q => z (q ▸ zero_mem O)
  obtain ⟨c, w382967⟩ : ∃ c : O, c.1 * a k = 1 := ⟨⟨_, (O.mem_or_inv_mem _).resolve_left z⟩, inv_mul_cancel₀ a0⟩
  obtain ⟨j, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := c) (fun q => by simp [q] at w382967) pi
  obtain ⟨e, f, -, q⟩ := h l
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (w662402 (v957874 b) e j (w591182 b) (fun m => by
    obtain ⟨t, s, p1, p2, w042049⟩ := v804236 hom m 1
    rw [w547274 (w591182 b), map_injective _ O.subtype_injective ((w110838 _ p1 (p2.map _)).trans (map_zero _).symm), zero_add] at w042049
    have := congrArg (eval (Pi.single k 1)) w042049
    rw [w675439, map_mul, eval_C, show b k = 1 from Subtype.ext ((mul_eq_right₀ a0).1 (hb k))] at this
    exact pi.not_isUnit (IsUnit.of_mul_eq_one _ this.symm))
    (Submodule.mem_sup.2 ⟨X l ^ e * v957874 b - C (u.1 * π ^ j) * f, by
      rw [Ideal.mem_comap, map_sub, map_mul, map_mul, map_pow, map_X, map_C, w678866, show (fun i => O.subtype (b i)) = (u.1 * π ^ j).1 • a from _root_.funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hb i, mul_left_comm, w382967, mul_one]; rfl, w336226, mul_left_comm]
      exact (mul_sub _ _ _ : C (u.1 * π ^ j).1 * (_ - _) = _) ▸ I.mul_mem_left _ q,
      _, Ideal.mul_mem_right f _ (Ideal.mem_span_singleton'.2 ⟨C u.1, by rw [map_mul, map_pow]⟩), sub_add_cancel _ _⟩))
  have w : (u⁻¹.1.1 : K) * u.1.1 = 1 := congrArg Subtype.val u.inv_mul
  rw [show π.1 ^ (j + r) * a i = π.1 ^ r * (b i * u⁻¹.1.1) by
    push_cast at w382967
    rw [← hb i]
    linear_combination (π.1 ^ r * b i * u⁻¹.1.1) * w382967 - (π.1 ^ (j + r) * b i * a k) * w]
  exact mul_mem (pow_mem π.2 _) (mul_mem (b i).2 u⁻¹.1.2)

theorem v469795 [IsDiscreteValuationRing O] {t : K} (t0 : t ≠ 0) (h : ∀ a, w682062 O I 1 (v957874 a) → ∀ i, t * a i ∈ O) : ∃ g : GL (Fin N) K, (∀ i j, g.val i j ∈ O) ∧ (∀ i, w682062 O I 1 (v957874 ((g⁻¹).val i))) ∧
    ∀ a, w682062 O I 1 (v957874 (a ᵥ* (g⁻¹).val)) → ∀ i, a i ∈ O := by
  let Λ : Submodule O (Fin N → K) := ⟨⟨⟨{a | w682062 O I 1 (v957874 a)}, fun {x y} a b => (congrArg (w682062 O I 1) (w411955 x y)).mpr (w682062.add a b)⟩, by simpa [v957874] using w682062.v665726 1⟩,
    fun c a p => (congrArg (w682062 O I 1) (w336226 c.1 a)).mpr ((w682062.C c).mul p)⟩
  have e : ∀ i, Pi.single i 1 ∈ Λ := fun i => (congrArg (w682062 O I 1) ((w317746 i).trans (map_X O.subtype i).symm)).mpr (.v376620 (isHomogeneous_X _ i))
  haveI : Submodule.IsLattice K Λ := ⟨(Submodule.fg_span (Set.finite_range fun i => (Pi.single i t⁻¹ : Fin N → K))).of_le fun a p =>
      (Submodule.mem_span_range_iff_exists_fun O).2 ⟨fun i => ⟨_, h a p i⟩, _root_.funext fun j => by
        simpa [Finset.sum_apply, Pi.single_apply, Algebra.smul_def] using (mul_right_comm t (a j) t⁻¹).trans (by rw [mul_inv_cancel₀ t0, one_mul])⟩,
    top_unique ((Pi.basisFun K _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => (Pi.basisFun_apply K _ i).symm ▸ e i)))⟩
  let b := Module.finBasisOfFinrankEq O Λ ((Submodule.IsLattice.finrank_of_pi K Λ).trans (Fintype.card_fin N))
  have r : ∀ a : Λ, (fun i => (b.repr a i).1) ᵥ* (of fun i => (b i).1) = a.1 := fun a => by
    rw [vecMul_eq_sum, ← congrArg Subtype.val (b.sum_repr a), Submodule.coe_sum]
    rfl
  have o : (of fun i j => (b.repr ⟨_, e i⟩ j).1) * (of fun i => (b i).1) = 1 := _root_.funext fun i => (r ⟨_, e i⟩).trans (w195761 i).symm
  refine ⟨⟨_, _, o, mul_eq_one_comm.1 o⟩, fun i j => Subtype.prop _, fun i => (b i).2, fun a p i => ?_⟩
  have := congrArg (· ᵥ* of fun i j => (b.repr ⟨_, e i⟩ j).1) (r ⟨a ᵥ* of fun i => (b i).1, p⟩)
  simp only [vecMul_vecMul, mul_eq_one_comm.1 o, vecMul_one] at this
  exact congrFun this i ▸ Subtype.prop _

theorem v105279 {π : O} (w837908 : π.1 ≠ 0) (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) {g : GL (Fin N) K} (gi : ∀ i j, g.val i j ∈ O) (w779923 : ∀ i, w682062 O I 1 (v957874 ((g⁻¹).val i)))
    {a : Fin N → O} (h : v795985 ((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}) (v957874 a)) : w682062 O I 1 (v957874 ((π.1⁻¹ • fun i => (a i).1) ᵥ* (g⁻¹).val)) := fun l => by
  obtain ⟨r, m⟩ : v957874 (fun j => (⟨_, gi l j⟩ : O)) ∈ (((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}).colon {v957874 a}).radical :=
    sum_mem fun j _ => Ideal.mul_mem_left _ _ ((h j).imp fun e q => Submodule.mem_colon_singleton.2 q)
  obtain ⟨j, p, _, q, s⟩ := Submodule.mem_sup.1 (Submodule.mem_colon_singleton.1 m)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 q
  have k := hom _ (v037707 g p) (r + 1)
  rw [eq_sub_of_add_eq s, smul_eq_mul] at k
  simp only [map_sub, map_mul, map_pow, w678866, w756811, map_C, algHom_C, algebraMap_eq, homogeneousComponent_C_mul] at k
  rw [show (fun j => O.subtype ⟨_, gi l j⟩) ᵥ* (g⁻¹).val = Pi.single l 1 from (congrFun g.mul_inv l).trans (w195761 l), w317746, w547274 ((isHomogeneous_X_pow l r).mul (w591182 _))] at k
  obtain ⟨e, f, u, v⟩ := w682062.comp (fun i => ⟨w591182 _, w779923 i⟩) (r + 1) c l
  refine ⟨e + r, f, u, ?_⟩
  have w : (C π.1⁻¹ : v288669 N K) * C (O.subtype π) = 1 := by rw [← map_mul]; exact (congrArg C (inv_mul_cancel₀ w837908)).trans C_1
  convert I.add_mem (I.mul_mem_left (C π.1⁻¹ * X l ^ e) k) v using 1
  rw [smul_vecMul, w336226, show (fun i => O.subtype (a i)) = fun i => (a i).1 from rfl]
  linear_combination (X l ^ e * homogeneousComponent (r + 1) (aeval (fun i => v957874 ((g⁻¹).val i)) (map O.subtype c))) * w

end w675311.F.w263788
