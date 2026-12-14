import P.M93345
import P.M68268
import P.M62131
import P.M19408

section

open w403962.w864268 w403962.v724242 w403962.v227629 w403962.w732699
namespace w595962

open Matrix Module NumberField Height

theorem w976926 (e : w456366 →+* ℂ) {ι : Type} {v : ι → w456366} {S : Set (ι →
    w456366)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span w456366 S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ :=
    (Algebra.linearMap w456366 ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → w456366) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span w456366 S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h =>
      exact fun c => h.elim fun y q =>
        q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem w124169 {K : Type} [Field K] [NumberField K] (i : K →+* w456366) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) :
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H :=
    hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact w741426 (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, w797778, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_,
    natDegree_comp_le.trans ((Nat.mul_le_mul deg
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
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by
      nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by
      positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (w797778.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by
        positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem w884518.w611123 {g N M r : ℕ} {Ω} {F : w340506 (Fin g) →
    ℂ} (hF : w884518 N Ω r F) (h : w021954 Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : v892385 (Fin g) (N * M),
      F (v422919 M (w881019 l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.w163248 h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := w158364 (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show w881019 (0 : v892385 (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (v422919 M (w881019 a))
  rw [z, w360844, show v422919 M (w881019 a) + _ = v422919 M l by
    rw [hq, v422919, v422919, w340534, w896139, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : w982096} {A : w440208 K} {e : w456366 →+* ℂ} {g k : ℕ}
    {F : w683817 A e g}
  {X : v748001 g k (w511088 A (e.comp (algebraMap K w456366))) (w523151 (e '' K))}

theorem w683817.v372544.w712860 (c : F.v372544 X) : w041200 F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have w032781 (m : v589840 g → ℤ) :
      w635763 X.Ω (w099752 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, w635763]
    rfl
  refine ⟨X.w499241, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.w499241.w643088
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (w032781 (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (w032781 m)).symm.trans
      ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem w683817.v372544.w683870 (c : F.v372544 X) {σ : w523151 (e '' K)}
    {γ : w115993 K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : w620177 A) :
    X.action σ (w511088.w560990 A e rfl P) = w511088.w560990 A e rfl (γ • P) := by
  refine w511088.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (w134788 e) P.v036027) =
    CategoryTheory.CategoryStruct.comp (w134788 e)
      (CategoryTheory.CategoryStruct.comp (w134788 (γ.1 : w456366 →+* w456366))
        P.v036027)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : w456366 →+* w456366) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext
    fun z => (h z).symm]

theorem w683817.v372544.v144756 (c : F.v372544 X) {ψ} (h : ∀ σ,
    X.w290905 σ ψ ψ) {x} (hx : X.map x = 0) {z : w456366}
    (hz : e z = ψ (4 • x)) (s : w115993 K) (fix : ∀ P : w620177 A, 4 ^ 2 • P = 0 →
      s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := w723346 e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.w838677 (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by
    rw [← map_nsmul, o, hx])
  let τ : w523151 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.w683870 (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem w808694 [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K,
    w992508 n z)
    (good : ∀ (w : w745039 K) (E : w758628 w), n < E.p →
      w145920 A w) {z : w456366}
    (h : ∀ s : w115993 K, (∀ P : w620177 A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) :
      w992508 n z := by
  intro p _ ι γ lt fr
  let E : w922753 (w877358.w980628 (ι.comp (algebraMap K w456366))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  let s : w115993 K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ w898583 (w877358.w980628 (ι.comp (algebraMap K w456366)))
    (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.w522751 _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow
      (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open CategoryTheory in
theorem w838412.w012522.w206666 {m : ℕ} {C : w838412 g k m} {A' : w440208 K}
    (h : C.w012522 A')
    (i : w926949 A A') : C.w012522 A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : w620177 A, (φ P).v036027 = P.v036027 ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨w874488.v663963 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [w874488.w859746 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (w874488.w859746 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.w361092 ≫ f.inv), (w874488.w859746 c f _ y).2 ?_⟩
    have : P.v036027 = ((P.w361092 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end w595962

end

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : w687479 →+* ℂ}

def w089635 (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ w340506 (Fin g) :=
  .mk' w099752 w340534

noncomputable def w457869 (h : w021954 Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g →
    ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : v748001 g k (w340506 (Fin g) ⧸ L.map (w089635 g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  w499241 := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (w089635 g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨w498431 Ω, h.w515119, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.w065110 _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem w571688 (h : w021954 Ω) (w568087 : κ ≠ 0) (alg : ∀ b,
    IsAlgebraic ℚ (w071700 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : v892385 (Fin g) N) :
      IsAlgebraic ℚ (v779970 N Ω (v422919 M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := w480518 h M₀ hM l b
  rw [q, mul_div_assoc, ← w262027]
  refine IsAlgebraic.mul (by simpa using w490886 (n * (1 / M ^ (2 : ℕ))))
    (w667191 (α := v892385 (Fin g) 2) (y := fun s => w071700 M Ω s / κ) (fun s =>
      ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := w321539 h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (w252331 Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (w232323 _)).2 (w010727 h (t d)), mul_div_assoc]
    exact (w490886 _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (w071700 M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace v748001

variable {C : Type} [AddCommGroup C] {X : v748001 g k C ⊥}

theorem v907411.w192247 {F : w340506 (Fin g) → ℂ} (h : X.v907411 F) (σ) :
    X.w290905 σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := v748001.w911925 e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.w287657 (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [w537319] at hz
  rw [w941737, w537319]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem w780163 (w568087 : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (w071700 8 X.Ω b / κ)) {w : v892385 (Fin g) (16 * k * M) →
      v892385 (Fin g) (16 * k) → w687479}
    (hw : ∀ l b, v779970 (16 * k) X.Ω (v422919 M (w881019 l)) b = κ * e (w l b)) {v : Fin m → _ →
      w687479}
    (span : Submodule.span w687479 (Set.range v) =
      Submodule.span w687479 ((fun b l =>
        w l b) '' {b | w101243 X.map.ker ((16 : ℝ) • w680086 b)})) :
    ∃ ψ : Fin m → w340506 (Fin g) → ℂ, X.w528823 ψ ∧
      (∀ i l, ψ i (v422919 M (w881019 l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.v907411 F) (h' : X.v907411 G) : X.v907411 (F + G) :=
    ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.v907411 0 := by simpa using (v748001.w249923 (X := X)).smul 0
  have value {b} (hb : w101243 X.map.ker ((16 : ℝ) • w680086 b)) (x) :
    X.v414582 b x = v779970 (16 * k) X.Ω x b := by
    rw [v414582, ite_eq_left hb, w944069 X.w499241]
  have lift : ∀ u ∈ Submodule.span w687479 (Set.range v), ∃ F, X.v907411 F ∧
    (∀ l, F (v422919 M (w881019 l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (w415959 b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ w568087]
      · obtain ⟨l, hl⟩ := X.integral _ (w298080 hx (dvd_mul_left n M))
        obtain rfl : x = v422919 (M * n) l := by
          rw [v422919, ← hl, ← Nat.cast_smul_eq_nsmul ℝ,
            inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact w571688 X.w499241 w568087 alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by
        simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).w192247 σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : w101243 X.map.ker ((16 : ℝ) • w680086 b)
  swap
  · rw [v414582, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ :=
    (Submodule.mem_span_range_iff_exists_fun w687479).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (w415959 b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ =>
    add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).v262091.w611123 X.w499241
      (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum,
          mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem w887255.w838394 {ψ : Fin m → w340506 (Fin g) → ℂ} {f Λ} (h : X.w887255 ψ f Λ)
    (s : X.w528823 ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * w100696 g (16 * k) ∣ M) {v : Fin m → v892385 (Fin g) (16 * k * M) →
      w687479}
    (val : ∀ i l, ψ i (v422919 M (w881019 l)) = e (v i l))
      {S : Set ((Fin (w100696 g (16 * k)) → Fin m) → w687479)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span w687479 S) {y : Fin m →
      ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.w499241.w643088
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (w100696 g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
        isHomogeneous_X ℂ (μ j)) _
    have sec := w884518.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).v262091) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.w611123 X.w499241 (Even.mul_right (by
      decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.w261796 s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := v834990.w354140 _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize w100696 g (16 * k) = d at *
    refine ne ((w418408.w068900 e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j,
      v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by
        simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b =>
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a =>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end v748001

end w595962

end

section

open w403962.w864268 w403962.v724242 w403962.w732699
namespace w595962

open Matrix

variable {g k m n : ℕ} {K : w158202}

theorem w134258 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ v610481 Ω ↔ ∃ l, w635763 Ω (w099752 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      w635763 Ω (w099752 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [w635763, w099752, w903786, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, w573381⟩ => ⟨_, (e v).symm.trans w573381⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem w867931 {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    (b : v892385 (Fin g) r) :
    ∃ b' : v892385 (Fin g) t, w881019 b' = s • w881019 b := by
  let f (x : Fin r) : Fin t := ⟨s * x, h ▸ Nat.mul_lt_mul_of_pos_left x.2 s₀.bot_lt⟩
  exact ⟨(f ∘ b.1, f ∘ b.2), by ext <;> simp [w881019, f]⟩

namespace w838412

variable (c : w838412 g k m)

def v922057 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) :=
  .closure {x | ∃ a ∈ c.classes, ∃ t, x = w881019 a + k • t}

theorem w392247 (k₀ : k ≠ 0) (b : v892385 (Fin g) (16 * k)) :
    c.w779492 b ↔ w101243 (c.v922057.map (w089635 g)) ((16 : ℝ) • w680086 b) := by
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have e (l) : (∃ z : ℤ, w040172 ((16 : ℝ) • w680086 b) (w089635 g l) = z) ↔
    (k : ℤ) ∣ (w881019 b).1 ⬝ᵥ l.2 - (w881019 b).2 ⬝ᵥ l.1 := by
    rw [w881204, smul_smul, w478646,
      show w089635 g l = w099752 l from rfl, w699023,
      show (16 : ℝ) * ((16 * k : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun z => by rw [inv_mul_eq_iff_eq_mul₀ k₁]; norm_cast
  refine ⟨?_, fun h a ha => (e _).1 (h _ ⟨_, AddSubgroup.subset_closure ⟨a, ha, 0, by simp⟩, rfl⟩)⟩
  rintro h _ ⟨l, hl, rfl⟩
  rw [e]
  induction hl using AddSubgroup.closure_induction with
  | mem _ q =>
    obtain ⟨a, ha, t, rfl⟩ := q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
      dotProduct_smul]
    rw [add_sub_add_comm, ← smul_sub, nsmul_eq_mul]
    exact (h a ha).add (dvd_mul_right _ _)
  | zero => simp
  | add _ _ _ _ p q =>
    simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm] using p.add q
  | neg _ _ p =>
    simpa only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg, neg_sub_neg, dvd_sub_comm] using p

end w838412

end w595962

end
