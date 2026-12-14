import P.M09072
import P.M75688

namespace w595962

open w814108 w217432 v790910 w242173.K Matrix Module NumberField Height

theorem w976926 (e : w340002 →+* ℂ) {ι : Type} {v : ι → w340002} {S : Set (ι → w340002)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span w340002 S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ := (Algebra.linearMap w340002 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → w340002) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span w340002 S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h => exact fun c => h.elim fun y q => q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem w124169 {K : Type} [Field K] [NumberField K] (i : K →+* w340002) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) : ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H := hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact w741426 (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, w797778, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_, natDegree_comp_le.trans ((Nat.mul_le_mul deg
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans_eq (mul_one _)), fun j => ?_, ?_⟩
  · have := congrArg (coeff · (minpoly ℤ (d * x)).natDegree) z
    simp only [comp_C_mul_X_coeff, (minpoly.monic int).coeff_natDegree] at this
    simp [d₀] at this
  · rw [comp_C_mul_X_coeff]
    rcases lt_or_ge H j with hj | hj
    · simp [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hj)]
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (w797778.trans hx) ((w624274 φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (w797778.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem w884518.w611123 {g N M r : ℕ} {Ω} {F : V (Fin g) → ℂ} (hF : w884518 N Ω r F) (h : w421579 Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : w529675 (Fin g) (N * M), F (v422919 M (w561525.up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.w163248 h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := w561525.v040221 (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show w561525.up (0 : w529675 (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (v422919 M (w561525.up a))
  rw [z, v159054, show v422919 M (w561525.up a) + _ = v422919 M l by
    rw [hq, v422919, v422919, w561525.w240570, w561525.w586524, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : w870640} {A : w807688.w589644 K} {e : w340002 →+* ℂ} {g k : ℕ} {F : w683817 A e g}
  {X : v748001 g k (w807688.w300491 A (e.comp (algebraMap K w340002))) (w807688.v050344 (e '' K))}

theorem w683817.v372544.w712860 (c : F.v372544 X) : w041200 F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have w032781 (m : v589840 g → ℤ) :
      w443008 X.Ω (w502884 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, w242173.K.w443008]
    rfl
  refine ⟨X.w499241, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.w499241.w867373
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (w032781 (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (w032781 m)).symm.trans ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem w683817.v372544.w683870 (c : F.v372544 X) {σ : w807688.v050344 (e '' K)} {γ : w807688.v419327 K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : w807688.w207321 A) :
    X.action σ (w807688.w300491.map A e rfl P) = w807688.w300491.map A e rfl (γ • P) := by
  refine w807688.w300491.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (w807688.w756521 e) P.v207258) =
    CategoryTheory.CategoryStruct.comp (w807688.w756521 e)
      (CategoryTheory.CategoryStruct.comp (w807688.w756521 (γ.1 : w340002 →+* w340002)) P.v207258)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : w340002 →+* w340002) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z => (h z).symm]

theorem w683817.v372544.v144756 (c : F.v372544 X) {ψ} (h : ∀ σ, X.w290905 σ ψ ψ) {x} (hx : X.map x = 0) {z : w340002}
    (hz : e z = ψ (4 • x)) (s : w807688.v419327 K) (fix : ∀ P : w807688.w207321 A, 4 ^ 2 • P = 0 → s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := w239205.T.w141057 e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.w838677 (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by rw [← map_nsmul, o, hx])
  let τ : w807688.v050344 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.w683870 (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem w808694 [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K, w992508 n z)
    (good : ∀ (w : w807688.w793557 K) (E : w807688.v200799 w), n < E.p → w807688.w966096 A w) {z : w340002}
    (h : ∀ s : w807688.v419327 K, (∀ P : w807688.w207321 A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) : w992508 n z := by
  intro p _ ι γ lt fr
  let E : v200799 (w711555.v113605 (ι.comp (algebraMap K w340002))) := ⟨p, ι, fun _ => Iff.rfl⟩
  let s : w807688.v419327 K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ w385141 (w711555.v113605 (ι.comp (algebraMap K w340002))) (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.w093269 _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open private w874488.v663963 w874488.w859746 from P.M10231 in
open CategoryTheory in
theorem w838412.w012522.w206666 {m : ℕ} {C : w838412 g k m} {A' : w807688.w589644 K} (h : C.w012522 A')
    (i : w926949 A A') : C.w012522 A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : w807688.w207321 A, (φ P).v207258 = P.v207258 ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨w874488.v663963 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [w874488.w859746 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (w874488.w859746 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (w874488.w859746 c f _ y).2 ?_⟩
    have : P.v207258 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end w595962
