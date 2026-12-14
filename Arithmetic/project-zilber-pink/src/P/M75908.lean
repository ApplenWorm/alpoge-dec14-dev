import Mathlib
import P.M81238
import P.M32929
import P.M75183

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix

section w776119
variable {n : ℕ}

def w332737 : Module.Basis (Module.Free.ChooseBasisIndex ℚ ℝ) ℚ ℝ := Module.Free.chooseBasis ℚ ℝ

def w947672 (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : w295602 n ℝ) : w295602 n ℚ := fun i => w332737.repr (z i) k

theorem w324794 (k : Module.Free.ChooseBasisIndex ℚ ℝ) : w947672 k (0 : w295602 n ℝ) = 0 := by
  funext i; simp [w947672]

theorem w602972 (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : w295602 n ℝ) : w947672 k (-z) = -w947672 k z := by
  funext i; simp [w947672]

theorem w117509 (k : Module.Free.ChooseBasisIndex ℚ ℝ) (M : w427199 n ℚ) (z : w295602 n ℝ) :
    w947672 k (M.map (Rat.cast : ℚ → ℝ) *ᵥ z) = M *ᵥ w947672 k z := by
  funext i
  simp only [w947672, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Rat.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem w775927 {U : w508236 n} {z : w295602 n ℝ} (hz : z ∈ w398963 U) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    w947672 k z ∈ U := by
  obtain ⟨m, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose u hu hcu using fun l => (g l).2
  have e : w947672 k (∑ l, f l • (g l : w295602 n ℝ)) = ∑ l, (w332737.repr (f l) k) • u l := by
    funext i
    simp only [w947672, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hcu l]
    simp only [w729349]
    rw [show f l * ((u l i : ℚ) : ℝ) = (u l i) • f l by rw [Rat.smul_def, mul_comm], map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [e]
  exact U.sum_mem fun l _ => U.smul_mem _ (hu l)

theorem w520751 {U : w508236 n} {z : w295602 n ℝ} (h : ∀ k, w947672 k z ∈ U) : z ∈ w398963 U := by
  classical
  let F := Finset.univ.biUnion fun i => (w332737.repr (z i)).support
  have hz : z = ∑ k ∈ F, w332737 k • w729349 (w947672 k z) := by
    funext i
    have e := w332737.linearCombination_repr (z i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (w332737.repr (z i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (w332737 k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, w729349, w947672, smul_eq_mul, Rat.smul_def]
    ring
  rw [hz]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h k, rfl⟩)

theorem w959092 (L : w148367 n) (a : w295602 n ℚ) : ad L ℝ (w729349 a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, w729349, Matrix.sum_apply]

theorem w147324 (L : w148367 n) (y : w295602 n ℝ) (a : w295602 n ℚ) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    w947672 k (ad L ℝ y *ᵥ w729349 a) = ad L ℚ (w947672 k y) *ᵥ a := by
  rw [w581521.L.w605519 y (w729349 a), w959092, w602972, w117509, ← w581521.L.w605519 (w947672 k y) a]

theorem w951828 {e : w295602 n ℚ} (h : e ≠ 0) : w729349 e ≠ 0 := fun h0 => h (funext fun i => by
  have := congrFun h0 i; simpa [w729349] using this)

theorem w822766 (L : w148367 n) (e v : w295602 n ℚ) :
    w729349 e ⬝ᵥ w825663 L ℝ *ᵥ w729349 v = ((e ⬝ᵥ w825663 L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [w729349, dotProduct, Matrix.mulVec, w825663]

theorem w114683 (v : w295602 n ℚ) : ∃ (d : ℕ) (a : w295602 n ℤ), 0 < d ∧ w684624 a = (d : ℚ) • v := by
  classical
  refine ⟨∏ i, (v i).den, fun i => (((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num, ?_, ?_⟩
  · exact Finset.prod_pos fun i _ => (v i).den_pos
  · funext i
    have hd : (v i).den ∣ ∏ j, (v j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h0 : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).den_ne_zero
    show (((((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num : ℤ) : ℚ) = ((∏ j, (v j).den : ℕ) : ℚ) * v i
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd h0, ← Rat.mul_den_eq_num]
    field_simp

theorem w208582 (V : w508236 n) : ∃ B : ℕ, w234091.w591806 V B := by
  classical
  let bV := Module.finBasis ℚ V
  choose d a hd ha using fun j => w114683 ((bV j : V) : w295602 n ℚ)
  let B : ℕ := (Finset.univ : Finset (Fin (Module.finrank ℚ V) × Fin n)).sup fun p => (a p.1 p.2).natAbs
  have hB : ∀ j i, |a j i| ≤ (B : ℤ) := fun j i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun p : Fin (Module.finrank ℚ V) × Fin n => (a p.1 p.2).natAbs)
      (Finset.mem_univ (j, i))
  refine ⟨B, fun w hw => ?_⟩
  have hmem : ∀ j, ((bV j : V) : w295602 n ℚ) ∈
      Submodule.span ℚ {x ∈ V | ∃ a', x = w684624 a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} := by
    intro j
    have hcz : w684624 (a j) ∈ V := by rw [ha j]; exact V.smul_mem _ (bV j).2
    have w660186 : w684624 (a j) ∈ Submodule.span ℚ {x ∈ V | ∃ a', x = w684624 a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} :=
      Submodule.subset_span ⟨hcz, a j, rfl, hB j⟩
    have e : ((bV j : V) : w295602 n ℚ) = ((d j : ℚ))⁻¹ • w684624 (a j) := by
      rw [ha j, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (hd j).ne'), one_smul]
    rw [e]; exact Submodule.smul_mem _ _ w660186
  have hw' := congrArg Subtype.val (bV.sum_repr ⟨w, hw⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hw'
  rw [← hw']
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
end w776119

section w118438
variable (D : w063846)

def w148440 (U : w508236 D.n) : w508236 D.n := ⨅ b ∈ U, U.comap (-(ad D.L ℚ b)).mulVecLin

theorem w899888 {U : w508236 D.n} {a : w295602 D.n ℚ} : a ∈ w148440 D U ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U := by
  simp only [w148440, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  exact forall₂_congr fun b _ => by rw [← w581521.L.w605519 a b]

theorem w168427 {U : w508236 D.n} (hU : D.Sub U) : D.Sub (w148440 D U) := by
  intro a ha a' ha'
  rw [w899888] at ha ha' ⊢
  intro b hb
  rw [w581521.L.w343292, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact U.sub_mem (ha _ (ha' b hb)) (ha' _ (ha b hb))

theorem w215361 {U : w508236 D.n} (hU : D.Sub U) : U ≤ w148440 D U := fun a ha =>
  (w899888 D).2 fun b hb => hU a ha b hb

theorem w407300 {U : w508236 D.n} {c : w295602 D.n ℚ} : c ∈ D.w481399 U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ c = 0 := by
  simp [w063846.w481399, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem w219204 (U : w508236 D.n) : D.w481399 U ≤ w148440 D U := fun c hc => (w899888 D).2 fun b hb => by
  rw [w581521.L.w605519 c b, (w407300 D).1 hc b hb, neg_zero]; exact U.zero_mem

def w068463 (t : w295602 D.n ℚ) : w508236 D.n := LinearMap.ker (ad D.L ℚ t).mulVecLin

theorem w246393 {t w : w295602 D.n ℚ} : w ∈ w068463 D t ↔ ad D.L ℚ t *ᵥ w = 0 := by
  simp [w068463, Matrix.mulVecLin_apply]

def w659927 (A : w508236 D.n) : w508236 D.n := A ⊓ ⨅ c ∈ A, LinearMap.ker (ad D.L ℚ c).mulVecLin

theorem w130222 {A : w508236 D.n} {a : w295602 D.n ℚ} : a ∈ w659927 D A ↔ a ∈ A ∧ ∀ c ∈ A, ad D.L ℚ c *ᵥ a = 0 := by
  simp [w659927, Submodule.mem_inf, Submodule.mem_iInf, Matrix.mulVecLin_apply]
end w118438

section w587351
variable {D : w063846} (V : w508236 D.n)

def w530881 : ℕ := Module.finrank ℚ (w295602 D.n ℚ ⧸ V)
def w447637 : Module.Basis (Fin (w530881 V)) ℚ (w295602 D.n ℚ ⧸ V) := Module.finBasis ℚ _
def w005611 (j : Fin (w530881 V)) : w295602 D.n ℚ := Classical.choose (Submodule.Quotient.mk_surjective V (w447637 V j))
theorem w174841 (j : Fin (w530881 V)) : Submodule.Quotient.mk (w005611 V j) = w447637 V j :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective V (w447637 V j))
def w749447 : w295602 D.n ℚ →ₗ[ℚ] (Fin (w530881 V) → ℚ) := (w447637 V).equivFun.toLinearMap ∘ₗ V.mkQ
def w382806 : (Fin (w530881 V) → ℚ) →ₗ[ℚ] w295602 D.n ℚ :=
  ∑ j, (LinearMap.proj j : (Fin (w530881 V) → ℚ) →ₗ[ℚ] ℚ).smulRight (w005611 V j)

theorem w433573 {w : w295602 D.n ℚ} : w749447 V w = 0 ↔ w ∈ V := by
  simp only [w749447, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem w206025 (c : Fin (w530881 V) → ℚ) : w749447 V (w382806 V c) = c := by
  have : V.mkQ (w382806 V c) = (w447637 V).equivFun.symm c := by
    simp only [w382806, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul, Submodule.mkQ_apply, w174841, Module.Basis.equivFun_symm_apply]
  simp only [w749447, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, this,
    LinearEquiv.apply_symm_apply]

def w055069 (a : w295602 D.n ℚ) : Matrix (Fin (w530881 V)) (Fin (w530881 V)) ℚ :=
  LinearMap.toMatrix' (w749447 V) * ad D.L ℚ a * LinearMap.toMatrix' (w382806 V)

theorem w110268 (a : w295602 D.n ℚ) (c : Fin (w530881 V) → ℚ) :
    w055069 V a *ᵥ c = w749447 V (ad D.L ℚ a *ᵥ w382806 V c) := by
  simp only [w055069, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]

theorem w074515 (hS : D.Sub V) {t : w295602 D.n ℚ} (ht : t ∈ V) (h : (w055069 V t).det ≠ 0) {w : w295602 D.n ℚ}
    (hw : ad D.L ℚ t *ᵥ w = 0) : w ∈ V := by
  have w573381 : w - w382806 V (w749447 V w) ∈ V := (w433573 V).1 (by rw [map_sub, w206025, sub_self])
  have h1 : w055069 V t *ᵥ w749447 V w = 0 := by
    rw [w110268, w433573]
    have e : ad D.L ℚ t *ᵥ w382806 V (w749447 V w) = -(ad D.L ℚ t *ᵥ (w - w382806 V (w749447 V w))) := by
      rw [Matrix.mulVec_sub, hw, zero_sub, neg_neg]
    rw [e]; exact V.neg_mem (hS t ht _ w573381)
  exact (w433573 V).1 (Matrix.eq_zero_of_mulVec_eq_zero h h1)

theorem w644908 {a : w295602 D.n ℚ} (hc : ∀ w, ad D.L ℚ a *ᵥ w ∈ V → w ∈ V) : (w055069 V a).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, w970366⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [w110268, w433573] at w970366
  have := (w433573 V).2 (hc _ w970366)
  rw [w206025] at this
  exact hc0 this

def w645876 : Matrix (Fin (w530881 V)) (Fin (w530881 V)) (MvPolynomial (Fin D.n) ℚ) :=
  Matrix.map (LinearMap.toMatrix' (w749447 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ) *
    ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ) *
    Matrix.map (LinearMap.toMatrix' (w382806 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ)

def w029323 : MvPolynomial (Fin D.n) ℚ := (w645876 V).det

theorem w748423 (a : w295602 D.n ℚ) : MvPolynomial.eval a (w029323 V) = (w055069 V a).det := by
  have e1 : Matrix.map (Matrix.map (LinearMap.toMatrix' (w749447 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (w749447 V) := by ext i j; simp
  have w694113 : Matrix.map (Matrix.map (LinearMap.toMatrix' (w382806 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (w382806 V) := by ext i j; simp
  have e2 : Matrix.map (ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = ad D.L ℚ a := by
    ext i j; simp [ad, Matrix.sum_apply]
  rw [w029323, RingHom.map_det, RingHom.mapMatrix_apply, w645876, Matrix.map_mul, Matrix.map_mul, e1, e2, w694113]
  rfl
end w587351

section w033913
variable {D : w063846}

theorem w555832 {V : w508236 D.n} {y : w295602 D.n ℝ} (hy : y ∈ w715738 D.L)
    (w463475 : ∀ z ∈ w398963 V, ad D.L ℝ y *ᵥ z ∈ w398963 V) (e : w295602 D.n ℚ) (he : e ∈ V)
    (h : ∀ v ∈ V, e ⬝ᵥ w825663 D.L ℚ *ᵥ v = 0) : e = 0 := by
  by_contra h0
  let φ : w295602 D.n ℝ →ₗ[ℝ] ℝ := Matrix.toBilin' (w825663 D.L ℝ) (w729349 e)
  have hφ : ∀ z, φ z = w729349 e ⬝ᵥ w825663 D.L ℝ *ᵥ z := fun z => Matrix.toBilin'_apply' _ _ _
  have w441061 : w398963 V ≤ LinearMap.ker φ := Submodule.span_le.2 (by
    rintro _ ⟨v, w573381, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, w822766, h v w573381, Rat.cast_zero])
  have hz : w729349 e ∈ w398963 V := Submodule.subset_span ⟨e, he, rfl⟩
  have h2 := w463475 _ (w463475 _ hz)
  have hθ : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ w729349 e ∈ w398963 V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (w398963 V).add_mem hz ((w398963 V).smul_mem _ h2)
  have hpos := hy.2.dotProduct_mulVec_pos (w951828 h0)
  have h3 : φ ((1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ w729349 e) = 0 := w441061 hθ
  rw [hφ] at h3
  have hs : star (w729349 e) = w729349 e := star_trivial _
  rw [hs, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, h3, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem w509136 {V : w508236 D.n} (hS : D.Sub V) {y : w295602 D.n ℝ} (hy : y ∈ w715738 D.L)
    (w463475 : ∀ z ∈ w398963 V, ad D.L ℝ y *ᵥ z ∈ w398963 V) {a : w295602 D.n ℚ} (ha : a ∈ V)
    (hz : ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ V) (w : w295602 D.n ℚ) (hw : ad D.L ℚ a *ᵥ w ∈ V) : w ∈ V := by
  let B : LinearMap.BilinForm ℚ (w295602 D.n ℚ) := Matrix.toBilin' (w825663 D.L ℚ)
  have hB : ∀ u v, B u v = u ⬝ᵥ w825663 D.L ℚ *ᵥ v := fun u v => Matrix.toBilin'_apply' _ u v
  have refl : B.IsRefl := fun u v h => by rw [hB] at h ⊢; rwa [w581521.L.w198395]
  have w730443 : (B.restrict V).Nondegenerate := by
    refine ⟨fun x hx => Subtype.ext (w555832 hy w463475 x x.2 fun v w573381 => ?_),
      fun x hx => Subtype.ext (w555832 hy w463475 x x.2 fun v w573381 => ?_)⟩
    · have := hx ⟨v, w573381⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      exact this
    · have := hx ⟨v, w573381⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      rw [w581521.L.w198395]; exact this
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl w730443
  have hw' : w ∈ V ⊔ B.orthogonal V := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨v, w573381, u, hu, rfl⟩ := Submodule.mem_sup.1 hw'
  have hu' : ∀ e ∈ V, e ⬝ᵥ w825663 D.L ℚ *ᵥ u = 0 := fun e he => by
    rw [← hB]; exact (LinearMap.BilinForm.mem_orthogonal_iff).1 hu e he
  have h1 : ad D.L ℚ a *ᵥ u ∈ V := by
    have e : ad D.L ℚ a *ᵥ u = ad D.L ℚ a *ᵥ (v + u) - ad D.L ℚ a *ᵥ v := by
      rw [Matrix.mulVec_add, add_sub_cancel_left]
    rw [e]; exact V.sub_mem hw (hS a ha v w573381)
  have h2 : ad D.L ℚ a *ᵥ u ∈ B.orthogonal V := (LinearMap.BilinForm.mem_orthogonal_iff).2 fun e he => by
    rw [hB]
    have := w581521.L.w519622 (L := D.L) a e u
    rw [hu' _ (hS a ha e he)] at this
    linarith
  have h3 : ad D.L ℚ a *ᵥ u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨h1, h2⟩
    exact (Submodule.mem_bot ℚ).1 this
  have h4 : u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨hz u h3, hu⟩
    exact (Submodule.mem_bot ℚ).1 this
  rw [h4, add_zero]; exact w573381
end w033913

theorem w879368 : w775030 := by
  intro D U y hN w126389
  obtain ⟨w793224, hUS, hUy⟩ := hN
  obtain ⟨a₀, w592186, ha₀⟩ := w126389
  have w361248 : D.Sub (w148440 D U) := w168427 D hUS
  have hUV : U ≤ w148440 D U := w215361 D hUS
  have w865262 : ∀ k, w947672 k y ∈ w148440 D U := fun k => (w899888 D).2 fun b hb => by
    rw [← w147324]; exact w775927 (hUy b hb) k
  have hyV : y ∈ w398963 (w148440 D U) := w520751 w865262
  have w040046 : ∀ a ∈ w148440 D U, ad D.L ℝ y *ᵥ w729349 a ∈ w398963 (w148440 D U) := fun a ha => w520751 fun k => by
    rw [w147324]; exact w361248 _ (w865262 k) _ ha
  have w463475 : ∀ z ∈ w398963 (w148440 D U), ad D.L ℝ y *ᵥ z ∈ w398963 (w148440 D U) := fun z hz => by
    have : w398963 (w148440 D U) ≤ (w398963 (w148440 D U)).comap (ad D.L ℝ y).mulVecLin := Submodule.span_le.2 (by
      rintro _ ⟨v, w573381, rfl⟩; exact w040046 v w573381)
    exact this hz
  have w788802 : D.w496948 (w148440 D U) y := ⟨w793224, w361248, w040046⟩
  have w365260 : y ∈ w715738 D.L := connectedComponentIn_subset _ _ w793224
  have w088819 : a₀ ∈ w148440 D U := hUV w592186
  have hz₀ : ∀ b, ad D.L ℚ a₀ *ᵥ b = 0 → b ∈ w148440 D U := fun b hb =>
    sup_le hUV (w219204 D U) (ha₀ b hb)
  have w557112 : (w055069 (w148440 D U) a₀).det ≠ 0 := w644908 _ (w509136 w361248 w365260 w463475 w088819 hz₀)
  obtain ⟨B, hB⟩ := w208582 (w148440 D U)
  obtain ⟨c, hc⟩ := w581521.w209888.w417231.w727795 D
  obtain ⟨t, x, w571560, w875704, w462405, -⟩ := hc (w148440 D U) y B (w029323 (w148440 D U)).totalDegree
    (w029323 (w148440 D U)) w788802 hB le_rfl ⟨a₀, w088819, by rw [w748423]; exact w557112⟩
  rw [w748423] at w462405
  obtain ⟨htV, w875704⟩ := w875704
  have w839337 : w068463 D (w684624 t) ≤ w148440 D U := fun w hw =>
    w074515 _ w361248 htV w462405 ((w246393 D).1 hw)
  have w238179 : w684624 t ∈ w659927 D (w068463 D (w684624 t)) := (w130222 D).2 ⟨(w246393 D).2 (w581521.L.w567354 _),
    fun c hc => by rw [w581521.L.w605519 c (w684624 t), (w246393 D).1 hc, neg_zero]⟩
  have w859824 : x ∈ w398963 (w659927 D (w068463 D (w684624 t))) := w520751 fun k => (w130222 D).2
    ⟨(w246393 D).2 (by
      rw [w581521.L.w605519 (w684624 t) (w947672 k x), ← w147324, w875704 _ htV (w581521.L.w567354 _), w324794, neg_zero]),
    fun c hc => by
      rw [w581521.L.w605519 c (w947672 k x), ← w147324, w875704 c (w839337 hc) (by
        rw [w581521.L.w605519 c (w684624 t), (w246393 D).1 hc, neg_zero]), w324794, neg_zero]⟩
  obtain ⟨T, ⟨hZT, w411612, w375616⟩, hmax⟩ := (set_has_maximal_iff_noetherian (R := ℚ) (M := w295602 D.n ℚ)).2
    inferInstance {A : w508236 D.n | w659927 D (w068463 D (w684624 t)) ≤ A ∧ A ≤ w068463 D (w684624 t) ∧
      ∀ a ∈ A, ∀ b ∈ A, ad D.L ℚ a *ᵥ b = 0}
    ⟨w659927 D (w068463 D (w684624 t)), le_rfl, inf_le_left, fun a ha b hb => by
      rw [w581521.L.w605519 a b, ((w130222 D).1 ha).2 b ((w130222 D).1 hb).1, neg_zero]⟩
  have w362383 : D.w481399 T = T := by
    apply le_antisymm
    · intro c hc
      rw [w407300] at hc
      have w927365 : c ∈ w068463 D (w684624 t) := (w246393 D).2 (hc _ (hZT w238179))
      by_contra w251034
      refine hmax (T ⊔ Submodule.span ℚ {c}) ⟨le_sup_of_le_left hZT,
        sup_le w411612 ((Submodule.span_singleton_le_iff_mem _ _).2 w927365), ?_⟩
        (lt_of_le_of_ne le_sup_left fun h => w251034 (by
          rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self c)))
      intro a ha b hb
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨p', hp', q', hq', rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hq
      obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hq'
      simp only [w581521.L.w512220, w581521.L.w758509, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul, w375616 p hp p' hp', hc p hp, w581521.L.w567354, w581521.L.w605519 c p', hc p' hp', neg_zero,
        smul_zero, add_zero]
    · intro a ha; rw [w407300]; exact fun x hx => w375616 x hx a ha
  refine ⟨w148440 D U, x, T, ⟨w793224, w361248, hyV⟩, fun a ha b hb => (w899888 D).1 ha b hb, w571560,
    ⟨w571560.1, fun a ha b hb => by rw [w375616 a ha b hb]; exact T.zero_mem,
      Submodule.span_mono (Set.image_mono (f := w729349) (SetLike.coe_subset_coe.2 hZT)) w859824⟩, w362383, w411612.trans w839337⟩

end w581521.E7
