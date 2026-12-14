import P.M71087
import P.M82957
import P.M40721
import P.M17344
import P.M14940
import P.M01556
import P.M29780

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix Height

def w623600 (B : ℝ) (z : ℂ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure v748001 (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : w340506 (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  w499241 : w021954 Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = w099752 l
  exponent : ∀ l, map (k • w099752 l) = 0
  conjugate : ∀ σ : Γ, ∃ F, w547856 Ω 1 F ∧
    (∀ l, map l = 0 → w360844 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 →
      action σ (map a) = map (U a) ∧
      σ.1 (w498431 Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (w244397 (16 * w040172 a b)) = w244397 (16 * w040172
          (U a) (U b))

namespace v748001

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : v748001 g k C Γ)

def v907411 (F : w340506 (Fin g) → ℂ) : Prop :=
  w547856 X.Ω 1 F ∧ ∀ l, X.map l = 0 → w360844 1 (16 • l) F = F

def w290905 (σ : Γ) (F F' : w340506 (Fin g) → ℂ) : Prop :=
  ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def v414582 (b : v892385 (Fin g) (16 * k)) : w340506 (Fin g) → ℂ :=
  if w101243 X.map.ker ((16 : ℝ) • w680086 b) then w360844 1 (w680086 b)
    (w498431 X.Ω) else 0

structure v149832 (M B : ℕ) (ω : ℂ) : Prop where
  low : w623600 B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure w773997 (M B : ℕ) (F : w340506 (Fin g) → ℂ) : Prop where
  w363672 : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → w623600 B (F x)

structure w528823 {ι : Type} (ψ : ι → w340506 (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.v907411 (ψ i)
  w192247 : ∀ σ i, X.w290905 σ (ψ i) (ψ i)
  w223354 : ∀ b, X.v414582 b ∈ Submodule.span ℂ (Set.range ψ)

structure w887255 {ι : Type} [Fintype ι] (ψ : ι → w340506 (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : w100347 f Λ
  mem_iff : ∀ a, w635763 X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (w635763 X.Ω a) = c • fun i => ψ i (16 • a)

end v748001

def w683817.v372544 {K : w158202} {A : w440208 K} {e : w687479 →+* ℂ} {g k : ℕ}
    (F : w683817 A e g)
    (X : v748001 g k (w511088 A (e.comp (algebraMap K w687479))) (w523151 (e '' K))) :
      Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ w635763 X.Ω a)) ∧
    ∀ σ P, (X.action σ P).v036027 = CategoryTheory.CategoryStruct.comp
      (w134788 (σ.1 : ℂ →+* ℂ)) P.v036027

end w595962

end

namespace w595962

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open w351061 w439130.w060234 in
private theorem w165037 {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem w753737 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (i : K →+* ℂ)
    (j : L →+* ℂ) :
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y =>
      (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem w623600.w149267 (h : w623600 B z) (h' : w623600 B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := w753737 i j
  rw [w165037] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y,
    w165037.2 ((w439130.w060234.w388556 φ x).trans_le hx),
    w165037.2 ((w439130.w060234.w388556 ψ y).trans_le hy)⟩

theorem w623600.mono (h : w623600 B z) (hB : B ≤ B') : w623600 B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem w623600.map (h : w623600 B z) (σ : RingAut ℂ) : w623600 B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem w623600.v021012 (h : w623600 B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem w623600.w443546 {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K}
    (h : w623600 B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := w753737 i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [w165037] at hy ⊢
  rwa [← w439130.w060234.w388556 φ, hxy, w439130.w060234.w388556]

theorem w623600.mul (h : w623600 B z) (h' : w623600 B' w) : w623600 (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.w149267 h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem w623600.add (h : w623600 B z) (h' : w623600 B' w) : w623600 (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.w149267 h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem w412408 (t : ℕ) : w623600 t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t,
    w165037.2 (w439130.w060234.w644862 t)⟩

theorem w623600.v227210 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, w623600 B (z j)) : w623600 (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem w623600.v078602 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, w623600 B (z j)) :
    w623600 (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using w412408 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem w623600.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j,
    w623600 B (ω j))
    (h' : ∀ j, w623600 B' (z j)) : w623600 (w764789 B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : w623600 (B * B + B') (ω j ^ i * z j) := by
    have p := w623600.v227210 (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (w623600.v078602 term).mono ?_
  rw [w764789]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem w397309 {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ}
    {x : ι → K}
    (h : ∀ l, w623600 B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := v834990.w888541 (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (logHeight₁_eq_logHeight _).symm.trans_le (h l).w443546

end w595962

section

open w403962.w864268 w403962.v724242
namespace w595962

open CategoryTheory

variable {K : w158202} [NumberField K] {A A' : w440208 K} {e : w687479 →+* ℂ} {g k : ℕ}
    {ι : Type}

section
open Matrix

omit [NumberField K] in
theorem w683817.w474459 (F : w683817 A e g) (F' : w683817 A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (v589840 g) (v589840 g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : v589840 g =>
    (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

theorem w836993.v157865 {P : Matrix (Fin g) (v589840 g) ℂ} {j : Matrix (v589840 g) (v589840 g) ℝ}
    (p : w836993 P j)
    {c : Matrix (v589840 g) (v589840 g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i =>
    ((1 : Matrix (v589840 g) (v589840 g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
theorem w683817.w010000 (F : w683817 A e g) (N : ℕ+) (m : v589840 g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (w511088.w560990 A e rfl : w620177 A →+ _) :=
    w973172 (w552837.w209709 A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem v314152.w563291 (h : v314152) (F : w683817 A e g) (F' : w683817 A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : w115993 K) (P : w620177 A) (P' : w620177 A') z w,
      IsOfFinAddOrder P → w511088.w560990 A e rfl P = F.exp z →
      w511088.w560990 A' e rfl P' = F'.exp (T z) →
        w511088.w560990 A e rfl (s • P) = F.exp w →
        w511088.w560990 A' e rfl (s • P') = F'.exp (T w)) :
    w926949 A A' := by
  obtain ⟨a, ha⟩ := F.w474459 F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.w474459 F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.w154870.v157865 ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul
      (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc,
        ← LinearMap.toMatrix'_comp]
    simp
  have linear := (w072622 F.w154870 F'.w154870).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.w546581 F' linear
  have value : ∀ q, w511088.w560990 A' e rfl (φ (F.torsion q)) = F'.exp
    (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) :=
          (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (w511088.w560990 A' e rfl : w620177 A' →+ _) :=
    w973172 (w552837.w209709 A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (w683817.w951574 hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
        (m i : ZMod N)) i)
      have hs := (F.w151986 s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.w010000 N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

theorem w091840 {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X)
    (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : w492717 P (f ⁻¹ᵁ U) (f.app U s) = w492717 (P ≫ f) U s := by
  unfold w492717
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : w874488 Y ι) (f : X ≅ Y)

instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

noncomputable def w874488.v663963 : w874488 X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  w614925 j := by rw [c.w614925, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [w091840, w091840, w091840]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [w091840]
    exact hp R e (P ≫ f.hom) hP

theorem w874488.w859746 {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι →
    R) :
    (c.v663963 f).w375031 P x ↔ c.w375031 (P ≫ f.hom.left) x := by
  simp only [w874488.w375031, w874488.v663963, w091840]
  rfl

end

omit [NumberField K] in
theorem w811898.w206666 {H : ℕ} {p : K → Prop} (h : w811898 H p A')
    (i : w926949 A A') :
    w811898 H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : w620177 A, (φ P).v036027 = P.v036027 ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.v663963 f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.w859746, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.w859746 f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.w361092 ≫ f.inv), (c.w859746 f _ y).2 ?_⟩
    have : P.v036027 = ((P.w361092 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end w595962

end

section

open w403962 w403962.w864268 w403962.v724242 w403962.v227629 w403962.w730781 w403962.w732699
namespace w595962

open CategoryTheory AlgebraicGeometry

variable {K : w158202} [NumberField K] {A A' : w440208 K} {e : w687479 →+* ℂ} {g k : ℕ}
    {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : v748001 g k C Γ}
  {ψ : ι → w340506 (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem v748001.w887255.tor (h : X.w887255 ψ f Λ)
    (w363672 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
      w208862 e Λ f := by
  obtain ⟨P, hP⟩ := X.w499241.w643088
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => v227629.w673185 e
    (w363672 i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem v748001.w887255.v251235 (h : X.w887255 ψ f Λ) (s : X.w528823 ψ) {σ : Γ} {n : ℕ}
    (n₀ : n ≠ 0) {a a' : w340506 (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
      w346392 f σ.1 (w635763 X.Ω a) (w635763 X.Ω a') := by
  obtain ⟨P, hP⟩ := X.w499241.w643088
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (w635763 X.Ω (n • b')) (w635763 X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul,
      sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.w192247 σ i n b b' n₀ (by
      rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem v748001.w887255.w998937 (h : X.w887255 ψ f Λ) (s : X.w528823 ψ)
    (tor : w208862 e Λ f) (σ : Γ) :
    ∃ φ, w242698 (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.w499241.w643088
  obtain ⟨γ, hγ⟩ := w001430 e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧
    X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine w552837.w779599 tor (fun x => (hγ x).symm) (fun z n n₀ m =>
    ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.v251235 s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.v251235 s n₀ ha ha', h.v251235 s n₀ hb hb', h.v251235 s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem w144128 [Fintype ι] (frames : w506796) (linear : v314152)
    {F : w683817 A e g}
    {X : v748001 g k _ _} (cover : F.v372544 X) {ψ : ι → w340506 (Fin g) →
      ℂ} {f Λ} (s : X.w528823 ψ) (h : X.w887255 ψ f Λ)
    (w363672 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : w440208 K) (c : w874488 A'.X ι), w926949 A A' ∧
      (∀ y : ι → w687479, (e ∘ y = fun i => ψ i 0) →
        c.w375031 (0 : w620177 A').v036027 y) ∧
      ∀ y : ι → w687479, (∃ P : w620177 A', c.w375031 P.v036027 y) ↔ y ≠ 0 ∧ ∃ z,
        ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) w363672
  obtain ⟨B, c, u, hu⟩ := tor.w701717 K fun σ hσ =>
    h.w998937 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : w752377 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.w298663 tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.w740060 tor (w := F'.exp) ⟨F'.w930496.1, F'.w930496.2, F'.w930496.3, F'.w930496.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.w499241.w643088
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (w635763 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → w687479) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : w316265 B, c.w511621 Q.v036027 y ∧ w765524.w560990 B e rfl Q = u z :=
        fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ :=
      w150003.w511621.v478784 c (algebraMap K w687479) e (P := (u z).w361092)
      ((hu.co z).w690989.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, w765524.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.w255389, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    linear.w563291 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z =>
      ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := w723346 e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.w489535 (g := γ) hσ (hQ'.trans ha') _).2 (h.v251235 s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (w511088.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change w134788 (σ : ℂ →+* ℂ) ≫ w134788 e ≫ Q.v036027 = w134788 e ≫ w134788
      (γ.1 : w687479 →+* w687479) ≫ Q.v036027
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (w134788 · ≫ Q.v036027) (RingHom.ext hσ)
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 :=
      w446669 B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (w765524.w560990 B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).w690989.1 (w150003.w511621.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by
      simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end w595962

end
