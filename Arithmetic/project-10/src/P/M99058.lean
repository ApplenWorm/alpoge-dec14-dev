module
public import P.M15497

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

private def w382309 (F : ℍ → ℂ) : Prop :=
  Function.Periodic (F ∘ ofComplex) 1 ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ IsBoundedAtImInfty F

private lemma w382309.add {F G : ℍ → ℂ} (hF : w382309 F) (hG : w382309 G) :
    w382309 (F + G) :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, hF.2.2.add hG.2.2⟩

private lemma w382309.v491926 {F : ℍ → ℂ} (c : ℂ) (hF : w382309 F) :
    w382309 (c • F) := by
  refine ⟨fun z ↦ ?_, hF.2.1.const_smul c, hF.2.2.const_smul_left c⟩
  simpa using congrArg (c * ·) (hF.1 z)

private lemma w382309.v078602 {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, w382309 (F i)) : w382309 (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ ↦ rfl, mdifferentiable_const, zero_form_isBoundedAtImInfty⟩
  | insert i t hi IH =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i t)).add
      (IH fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma w382309.v329916 {F : ℍ → ℂ} (hF : w382309 F) (τ : ℍ) :
    HasSum (fun n ↦ (qExpansion 1 F).coeff n * Function.Periodic.qParam 1 τ ^ n) (F τ) := by
  simpa [smul_eq_mul] using τ.hasSum_qExpansion one_pos hF.1 hF.2.1 hF.2.2

private lemma w382309.v525716 {F : ℍ → ℂ} {c : ℕ → ℂ} (hF : w382309 F)
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (F τ)) (n : ℕ) :
    (qExpansion 1 F).coeff n = c n := by
  let G : C(ℍ, ℂ) := ⟨F, hF.2.1.continuous⟩
  exact (UpperHalfPlane.qExpansion_coeff_unique (f := G) one_pos
    (analyticAt_cuspFunction_zero one_pos hF.1 hF.2.1 hF.2.2)
    (fun τ ↦ by simpa [G, smul_eq_mul] using hc τ) n).symm

private lemma w382309.ext {F G : ℍ → ℂ} (hF : w382309 F) (hG : w382309 G)
    (h : ∀ n, (qExpansion 1 F).coeff n = (qExpansion 1 G).coeff n) : F = G := by
  funext τ
  exact (hF.v329916 τ).unique (by simpa [h] using hG.v329916 τ)

private lemma w382309.v976259 {ι : Type*} (s : Finset ι) (w : ι → ℂ) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, w382309 (F i)) (n : ℕ) :
    (qExpansion 1 (∑ i ∈ s, w i • F i)).coeff n = ∑ i ∈ s, w i * (qExpansion 1 (F i)).coeff n := by
  refine w382309.v525716 (c := fun n ↦ ∑ i ∈ s, w i * (qExpansion 1 (F i)).coeff n)
    (w382309.v078602 s fun i hi ↦ (hF i hi).v491926 (w i)) (fun τ ↦ ?_) n
  have := hasSum_sum fun i hi ↦ ((hF i hi).v329916 τ).mul_left (w i)
  simpa [Finset.sum_apply, Finset.sum_mul, mul_assoc] using this

private lemma w317957 {M : ℕ} (f : CuspForm (Gamma0 M) 2) : w382309 f := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  exact ⟨SlashInvariantFormClass.periodic_comp_ofComplex f h1, ModularFormClass.holo f,
    ModularFormClass.bdd_at_infty f⟩

private lemma w785079 {M h : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : w669086 f a) (x : ZMod h) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (if (n : ZMod h) = x then (a n : ℂ) else 0) *
      Function.Periodic.qParam 1 τ ^ n) (w817407 a h x τ) := by
  have hs : Summable fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n := by
    have hc : ∀ n, (qExpansion 1 f).coeff n = a n := hf
    simpa [hc] using ((w317957 f).v329916 τ).summable
  have hi := hs.indicator {n : ℕ | (n : ZMod h) = x}
  have he : ({n : ℕ | (n : ZMod h) = x}.indicator fun n : ℕ ↦
      (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) = fun n : ℕ ↦
      (if (n : ZMod h) = x then (a n : ℂ) else 0) * Function.Periodic.qParam 1 τ ^ n := by
    funext n
    by_cases hn : (n : ZMod h) = x <;> simp [Set.indicator, hn]
  rw [he] at hi
  convert hi.hasSum using 1
  unfold w817407
  congr 1
  funext n
  split_ifs <;> simp

private lemma w495252 (c k : ℕ) : w851535 c ^ k = w851535 (k * c) := by
  induction k with
  | zero => rw [pow_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [w851535]
  | succ k ih =>
    rw [pow_succ, ih]
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp only [w851535, Matrix.SpecialLinearGroup.coe_mk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul]

private lemma w421833 (γ : SL(2, ℤ)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ γ : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) :=
  rfl

private lemma w950569 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (g X : GL (Fin 2) ℝ)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M)
    (h : Matrix.SpecialLinearGroup.mapGL ℝ γ * g = g * X) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] (g * X) = (f : ℍ → ℂ) ∣[(2 : ℤ)] g := by
  rw [← h, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)]

private lemma w479144 (a b c d : ℤ) (h : a * d - b * c = 1) :
    ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] :=
  ⟨⟨!![a, b; c, d], by simp [Matrix.det_fin_two, h]⟩, rfl⟩

private lemma w941491 (c : ℕ) :
    (w851535 c : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (c : ℤ), 1] :=
  rfl

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma w539324 (h m k i : ℕ) (hh : h ≠ 0) :
    ∃ γ ∈ Gamma0 (h ^ 3 * m), mapGL ℝ γ *
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (w851535 (k * (h ^ 2 * m)))) =
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (w851535 (k * (h ^ 2 * m)))) *
        upperRightHom 1 := by
  obtain ⟨γ, hγ⟩ := w479144
    (1 - (k * (h ^ 2 * m) : ℤ) - (k * (h ^ 2 * m) : ℤ) * (i * k * h * m))
    ((1 + (i * k * h * m : ℤ)) ^ 2) (-(k * (h ^ 2 * m) : ℤ) ^ 2)
    (1 + (k * (h ^ 2 * m) : ℤ) + (k * (h ^ 2 * m) : ℤ) * (i * k * h * m)) (by ring)
  refine ⟨γ, Gamma0_mem.mpr ((CharP.intCast_eq_zero_iff (ZMod _) _ _).mpr ?_), ?_⟩
  · rw [hγ]
    exact ⟨-(k ^ 2 * h * m : ℤ), by simp; ring⟩
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    refine Units.ext ?_
    ext a b
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, w421833, hγ,
      w941491, upperRightHom_apply]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma w632231 (h m i : ℕ) (hh : h ≠ 0) :
    ∃ γ ∈ Gamma0 (h ^ 3 * m), mapGL ℝ γ * upperRightHom ((i : ℝ) / h) =
      upperRightHom ((i : ℝ) / h) * mapGL ℝ (w851535 (h ^ 3 * m)) := by
  obtain ⟨γ, hγ⟩ := w479144 (1 + (i * h ^ 2 * m : ℤ)) (-(i ^ 2 * h * m : ℤ))
    (h ^ 3 * m : ℤ) (1 - (i * h ^ 2 * m : ℤ)) (by ring)
  refine ⟨γ, Gamma0_mem.mpr ((CharP.intCast_eq_zero_iff (ZMod _) _ _).mpr ?_), ?_⟩
  · rw [hγ]
    exact ⟨1, by simp⟩
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    refine Units.ext ?_
    ext a b
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, w421833, hγ,
      w941491, upperRightHom_apply]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

private lemma w954472 (F : ℍ → ℂ) (γ : SL(2, ℤ)) :
    F ∣[(2 : ℤ)] γ = F ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ :=
  rfl

private lemma w640128 (F : ℍ → ℂ) (s : ℝ) (τ : ℍ) :
    (F ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom s) τ = F (s +ᵥ τ) := by
  have : Matrix.GeneralLinearGroup.upperRightHom s • τ = s +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  rw [ModularForm.slash_apply, this]
  simp [σ, denom, Matrix.GeneralLinearGroup.val_det_apply]

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma w497356 (N : ℕ) [NeZero N] (r : ℚ) (γ : SL(2, ℤ)) :
    IsCusp ((upperRightHom (r : ℝ) * mapGL ℝ γ) • OnePoint.infty)
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff]
  refine ⟨(upperRightHom r * mapGL ℚ γ) • OnePoint.infty, ?_⟩
  rw [← Rat.coe_castHom, OnePoint.map_smul, OnePoint.map_infty, map_mul]
  congr 2
  · refine Units.ext ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · rw [← (Rat.castHom ℝ).algebraMap_toAlgebra, map_mapGL]

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma w833341 {h m : ℕ} (hh : h ≠ 0) (hm : m ≠ 0)
    (f : CuspForm (Gamma0 (h ^ 3 * m)) 2) (k i : ℕ) :
    w382309 ((f : ℍ → ℂ) ∣[(2 : ℤ)]
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (w851535 (k * (h ^ 2 * m))))) := by
  have : NeZero (h ^ 3 * m) := ⟨by positivity⟩
  refine ⟨UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_,
    (ModularFormClass.holo f).slash 2 _, ?_⟩
  · obtain ⟨γ, hγ, hconj⟩ := w539324 h m k i hh
    refine (w640128 _ 1 τ).symm.trans ?_
    rw [← SlashAction.slash_mul, w950569 f _ _ γ hγ hconj]
  · have hc := w497356 (h ^ 3 * m) ((i : ℚ) / h) (w851535 (k * (h ^ 2 * m)))
    push_cast at hc
    exact ((CuspFormClass.zero_at_cusps f hc) _ rfl).isBoundedAtImInfty

private lemma w235069 {h : ℕ} [NeZero h] (j : ZMod h) (τ : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 (((j.val : ℝ) / h +ᵥ τ : ℍ) : ℂ) ^ n =
      Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j) := by
  have hj : ((n : ZMod h) * j) = (((n * j.val : ℕ) : ℤ) : ZMod h) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  rw [hj, ZMod.stdAddChar_coe, Function.Periodic.qParam, Function.Periodic.qParam,
    UpperHalfPlane.coe_vadd, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma w594005 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : w669086 f a) (x : ZMod h) :
    w817407 a h x = (h : ℂ)⁻¹ • ∑ j : ZMod h, ZMod.stdAddChar (-(x * j)) •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom ((j.val : ℝ) / h)) := by
  funext τ
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  refine (w785079 hf x τ).unique ?_
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, w640128]
  have H : ∀ j : ZMod h, HasSum (fun n : ℕ ↦ ZMod.stdAddChar (-(x * j)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j)))
      (ZMod.stdAddChar (-(x * j)) * f ((j.val : ℝ) / h +ᵥ τ)) := by
    intro j
    refine HasSum.mul_left _ ?_
    convert (w317957 f).v329916 ((j.val : ℝ) / h +ᵥ τ) using 1
    funext n
    rw [hf n, w235069, mul_assoc]
  convert (hasSum_sum fun j _ ↦ H j).mul_left (h : ℂ)⁻¹ using 1
  funext n
  have key : ∑ j : ZMod h, ZMod.stdAddChar (-(x * j)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j)) =
      (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n *
        ∑ j : ZMod h, ZMod.stdAddChar (j * ((n : ZMod h) - x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show j * ((n : ZMod h) - x) = -(x * j) + (n : ZMod h) * j by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [key, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar h), ZMod.card]
  by_cases hn : (n : ZMod h) = x
  · simp [hn]
    field_simp
  · simp [hn, sub_eq_zero]

private lemma w230956 {h : ℕ} (m : ℕ) (hh : h ≠ 0) : h ^ 3 * m / h = h ^ 2 * m := by
  rw [show h ^ 3 * m = h * (h ^ 2 * m) by ring, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]

private lemma w140290 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : w669086 f a) (x : ZMod h) (k : ℕ) :
    w382309 (w817407 a h x ∣[(2 : ℤ)] (w851535 (M / h) ^ k)) := by
  obtain ⟨m, rfl⟩ := hh
  have w767044 : h ≠ 0 := NeZero.ne h
  have hm : m ≠ 0 := by rintro rfl; simp at hM
  rw [w230956 m w767044, w495252, w594005 hf, ModularForm.SL_smul_slash,
    SlashAction.sum_slash]
  refine w382309.v491926 _ (w382309.v078602 _ fun j _ ↦ ?_)
  rw [ModularForm.SL_smul_slash, w954472, ← SlashAction.slash_mul]
  exact w382309.v491926 _ (w833341 w767044 hm f k j.val)

private lemma w850446 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : w669086 f a) (x : ZMod h) :
    w817407 a h x ∣[(2 : ℤ)] (w851535 (M / h) ^ h) = w817407 a h x := by
  obtain ⟨m, rfl⟩ := hh
  have w767044 : h ≠ 0 := NeZero.ne h
  rw [w230956 m w767044, w495252, w594005 hf, ModularForm.SL_smul_slash,
    SlashAction.sum_slash]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ModularForm.SL_smul_slash, w954472, ← SlashAction.slash_mul]
  obtain ⟨γ, hγ, hconj⟩ := w632231 h m j.val w767044
  rw [show h * (h ^ 2 * m) = h ^ 3 * m by ring, w950569 f _ _ γ hγ hconj]

private lemma w245693 (w926297 : w310249) (hsq : w189580)
    {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M p : ℕ} (hE : w352087 W a)
    (hL : w821610 a M) (hp : p.Prime) (hp2 : p ^ 2 ∣ M) (n : ℕ) : a (p * n) = 0 := by
  obtain ⟨-, -, w904687⟩ := hE
  by_cases hΔ : (p : ℤ) ∣ W.Δ
  · have hrel : ∀ n, a (p * n) = w083312 W p * a n := fun n ↦ by
      rw [w904687 p n hp]; simp [w264385, hΔ]
    by_cases he : w083312 W p = 0
    · rw [hrel, he, zero_mul]
    · exact absurd hp2 (hsq a M p (w083312 W p) hp hL he hrel)
  · have hrel : ∀ n, a (p * n) = w083312 W p * a n -
        if p ∣ n then (p : ℤ) * a (n / p) else 0 := fun n ↦ by
      rw [w904687 p n hp]; simp [w264385, hΔ]
    exact absurd (dvd_trans (dvd_pow_self p two_ne_zero) hp2)
      (w926297 a M p (w083312 W p) hp hL hrel)

private lemma w533601 (w926297 : w310249) (hdvd : w881401)
    {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M : ℕ} (hE : w352087 W a)
    (hL : w821610 a M) (l : ℕ) (hl : l.Prime) (n : ℕ) :
    a (l * n) = w083312 W l * a n - if l ∣ n ∧ ¬ l ∣ M then (l : ℤ) * a (n / l) else 0 := by
  obtain ⟨-, w350689, w904687⟩ := hE
  obtain ⟨f, hf⟩ := hL.2.1
  by_cases hΔ : (l : ℤ) ∣ W.Δ
  · have w104236 : l ∣ M := hdvd M l f a (w083312 W l) hl hf (by rw [w350689]; exact one_ne_zero)
      fun n ↦ by rw [w904687 l n hl]; simp [w264385, hΔ]
    rw [w904687 l n hl]; simp [w264385, hΔ, w104236]
  · have w104236 : ¬ l ∣ M := w926297 a M l (w083312 W l) hl hL
      fun n ↦ by rw [w904687 l n hl]; simp [w264385, hΔ]
    rw [w904687 l n hl]; simp [w264385, hΔ, w104236]

private lemma w225074 {p M : ℕ} (hp : p.Prime) (e : ℕ → ℤ) {b d : ℕ → ℂ}
    (w055743 : b 0 = 0) (w579870 : d 0 = 0) (w539633 : ∀ n, b (p * n) = 0) (w350140 : ∀ n, d (p * n) = 0)
    (hb : ∀ l, l.Prime → l ≠ p → ∀ n,
      b (l * n) = e l * b n - if l ∣ n ∧ ¬ l ∣ M then (l : ℂ) * b (n / l) else 0)
    (hd : ∀ l, l.Prime → l ≠ p → ∀ n,
      d (l * n) = e l * d n - if l ∣ n ∧ ¬ l ∣ M then (l : ℂ) * d (n / l) else 0)
    (h1 : b 1 = d 1) : b = d := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [w055743, w579870]
      · exact h1
    · by_cases hpn : p ∣ n
      · obtain ⟨m, rfl⟩ := hpn
        rw [w539633, w350140]
      · obtain ⟨l, hl, hln⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
        have w159769 : l ≠ p := by rintro rfl; exact hpn hln
        obtain ⟨m, rfl⟩ := hln
        have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
        have hml : m < l * m := by have := hl.two_le; nlinarith
        rw [hb l hl w159769 m, hd l hl w159769 m, ih m hml]
        split_ifs
        · rw [ih (m / l) (lt_of_le_of_lt (Nat.div_le_self _ _) hml)]
        · rfl

private noncomputable def w705363 (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (x y : ZMod h) : ℍ → ℂ :=
  ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(y * k))) •
    w817407 a h x ∣[(2 : ℤ)] (w851535 (M / h) ^ k.val)

private lemma w411992 (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (x : ZMod h) :
    ∑ y : ZMod h, w705363 a M h x y = w817407 a h x := by
  have hc (k : ZMod h) := AddChar.sum_mulShift (-k) (ZMod.isPrimitive_stdAddChar h)
  simp only [w705363, mul_neg, neg_eq_zero, ZMod.card] at hc ⊢
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hc]
  rw [Finset.sum_eq_single (0 : ZMod h) (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp [Nat.cast_ne_zero.mpr (NeZero.ne h)]

private lemma w598004 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : w669086 f a) (x : ZMod h) (j : ℕ) :
    w817407 a h x ∣[(2 : ℤ)] (w851535 (M / h) ^ j) =
      w817407 a h x ∣[(2 : ℤ)] (w851535 (M / h) ^ (j % h)) := by
  conv_lhs => rw [← Nat.div_add_mod j h, pow_add, pow_mul, SlashAction.slash_mul]
  congr 1
  induction j / h with
  | zero => simp
  | succ n ih => rw [pow_succ, SlashAction.slash_mul, ih, w850446 hM hh hf]

private lemma w375591 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : w669086 f a) (x y : ZMod h) :
    w705363 a M h x y ∣[(2 : ℤ)] w851535 (M / h) =
      ZMod.stdAddChar y • w705363 a M h x y := by
  have w107972 (k : ZMod h) : (w817407 a h x ∣[(2 : ℤ)] (w851535 (M / h) ^ k.val)) ∣[(2 : ℤ)]
      w851535 (M / h) = w817407 a h x ∣[(2 : ℤ)] (w851535 (M / h) ^ (k + 1).val) := by
    rw [← SlashAction.slash_mul, ← pow_succ, w598004 hM hh hf x (k.val + 1),
      ← ZMod.val_natCast]
    push_cast
    rw [ZMod.natCast_zmod_val]
  simp only [w705363, SlashAction.sum_slash, ModularForm.SL_smul_slash, w107972, Finset.smul_sum,
    smul_smul]
  conv_lhs => rw [← (Equiv.subRight (1 : ZMod h)).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [show -(y * (j - 1)) = y + -(y * j) by ring, AddChar.map_add_eq_mul, mul_left_comm]

private lemma w568988 {p α n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    IsUnit (n : ZMod (p ^ α)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    (Nat.Coprime.pow_right α (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hn)))

private lemma w817596 {p α n : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hn : p ∣ n) :
    ¬ IsUnit (n : ZMod (p ^ α)) := fun hu ↦ by
  have hc : Nat.Coprime n p :=
    ((ZMod.isUnit_iff_coprime _ _).mp hu).coprime_dvd_right (dvd_pow_self p (by omega))
  exact hp.ne_one (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hn dvd_rfl))

private lemma w521325 {a : ℕ → ℤ} {p α : ℕ} (hp : p.Prime)
    (ha : ∀ n, a (p * n) = 0) {x : ZMod (p ^ α)} (hx : ¬ IsUnit x) :
    w817407 a (p ^ α) x = 0 := by
  funext τ
  simp only [w817407, Pi.zero_apply]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  split_ifs with hn
  · obtain ⟨m, rfl⟩ : p ∣ n := not_not.mp fun hpn ↦ hx (hn ▸ w568988 hp hpn)
    simp [ha m]
  · rfl

private lemma w659159 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : w669086 f a) : ∑ x : ZMod h, w817407 a h x = (f : ℍ → ℂ) := by
  funext τ
  rw [Finset.sum_apply]
  refine (hasSum_sum fun x _ ↦ w785079 hf x τ).unique ?_
  have hc : ∀ n, (qExpansion 1 f).coeff n = a n := hf
  convert (w317957 f).v329916 τ using 2 with n
  rw [← Finset.sum_mul, Finset.sum_ite_eq, hc]
  simp

private lemma w373799 {F : ℍ → ℂ} {γ : SL(2, ℤ)} {z : ℂ}
    (h : F ∣[(2 : ℤ)] γ = z • F) (n : ℕ) : F ∣[(2 : ℤ)] (γ ^ n) = z ^ n • F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, SlashAction.slash_mul, ih, ModularForm.SL_smul_slash, h, smul_smul, pow_succ]

theorem w394248 : w967382 := by
  intro w045602 w401565 w926297 hsq hdvd w959579 w903318 W a M p α _ _ hE hL hp hα hh
  have hpq : p ∣ p ^ α := dvd_pow_self p (by omega)
  have w780477 : p ^ α ∣ M := dvd_trans (dvd_pow_self _ three_ne_zero) hh
  have w729626 : p ∣ M := dvd_trans hpq w780477
  have hM : 1 ≤ M := hL.1
  obtain ⟨f, hf⟩ := hL.2.1
  have hap : ∀ n, a (p * n) = 0 := w245693 w926297 hsq hE hL hp
    (dvd_trans (pow_dvd_pow_of_dvd hpq 2) (dvd_trans (pow_dvd_pow _ (by norm_num)) hh))
  have hR := w140290 hM hh hf
  have w221876 (x : ZMod (p ^ α)) : w382309 (w817407 a (p ^ α) x) := by simpa using hR x 0
  have hS (x y : ZMod (p ^ α)) : w382309 (w705363 a M (p ^ α) x y) :=
    w382309.v078602 _ fun k _ ↦ (hR x k.val).v491926 _
  obtain ⟨hsupp, -⟩ := w045602 a M (p ^ α) hM hh ⟨f, hf⟩
  have w901280 (x y : ZMod (p ^ α)) (n : ℕ) (hn : (n : ZMod (p ^ α)) ≠ x) :
      (qExpansion 1 (w705363 a M (p ^ α) x y)).coeff n = 0 := by
    rw [w705363, w382309.v976259 _ _ fun k _ ↦ hR x k.val]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hsupp x k.val n hn, mul_zero]
  have hT (t : ZMod (p ^ α)) (n : ℕ) : (qExpansion 1 (w142257 a M (p ^ α) t)).coeff n =
      ∑ x : (ZMod (p ^ α))ˣ, (qExpansion 1 (w705363 a M (p ^ α) x
        (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _)))).coeff n := by
    have := w382309.v976259 Finset.univ (fun _ ↦ (1 : ℂ)) (F := fun x : (ZMod (p ^ α))ˣ ↦
      w705363 a M (p ^ α) x (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _))) (fun x _ ↦ hS _ _) n
    simp only [one_smul, one_mul] at this
    rw [← this]
    simp only [w142257, w705363, mul_assoc]
  have w000959 (t : ZMod (p ^ α)) (n : ℕ) (hn : ¬ IsUnit (n : ZMod (p ^ α))) :
      (qExpansion 1 (w142257 a M (p ^ α) t)).coeff n = 0 := by
    rw [hT]
    exact Finset.sum_eq_zero fun x _ ↦ w901280 _ _ n fun h ↦ hn (h ▸ x.isUnit)
  have hmul (t : ZMod (p ^ α)) (n : ℕ) : (qExpansion 1 (w142257 a M (p ^ α) t)).coeff n =
      (qExpansion 1 (w142257 a M (p ^ α) t)).coeff 1 * a n := by
    refine congrFun (w225074 (M := M) hp (fun l ↦ w083312 W l)
      (b := fun n ↦ (qExpansion 1 (w142257 a M (p ^ α) t)).coeff n)
      (d := fun n ↦ (qExpansion 1 (w142257 a M (p ^ α) t)).coeff 1 * a n)
      (w000959 t 0 (w817596 hp hα (dvd_zero p))) (by simp [hE.1])
      (fun n ↦ w000959 t _ (w817596 hp hα (dvd_mul_right p n))) (fun n ↦ by simp [hap n])
      (fun l hl w159769 n ↦ w401565 a M (p ^ α) l (w083312 W l) t hM hh ⟨f, hf⟩ hl
        (fun hd ↦ w159769 ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd)))
        (w533601 w926297 hdvd hE hL l hl) n)
      (fun l hl _ n ↦ ?_) (by simp [hE.2.1])) n
    rw [w533601 w926297 hdvd hE hL l hl n]
    split_ifs <;> push_cast <;> ring
  set c : ZMod (p ^ α) → ℂ := fun t ↦ (qExpansion 1 (w142257 a M (p ^ α) t)).coeff 1
  have w036682 (x : (ZMod (p ^ α))ˣ) (y : ZMod (p ^ α)) :
      w705363 a M (p ^ α) x y = c (y * x) • w817407 a (p ^ α) x := by
    refine w382309.ext (hS _ _) ((w221876 _).v491926 _) fun n ↦ ?_
    rw [w382309.v525716 ((w221876 _).v491926 (c (y * x)))
      (c := fun n ↦ c (y * x) * ((if (n : ZMod (p ^ α)) = x then (a n : ℂ) else 0))) (fun τ ↦ by
        simpa [mul_assoc] using (w785079 hf (x : ZMod (p ^ α)) τ).mul_left (c (y * x)))]
    by_cases hn : (n : ZMod (p ^ α)) = x
    · have := hT (y * x) n
      rw [Finset.sum_eq_single x
        (fun z _ hzx ↦ w901280 _ _ n fun h ↦ hzx (Units.ext (h.symm.trans hn))) (by simp),
        Units.mul_inv_cancel_right] at this
      rw [← this, hmul, ite_eq_left_of_eq_true _ _ (eq_true hn)]
    · rw [w901280 _ _ n hn, ite_eq_right_of_eq_false _ _ (eq_false hn), mul_zero]
  have w022294 (x : (ZMod (p ^ α))ˣ) (t : ZMod (p ^ α)) (ht : c t ≠ 0) :
      w817407 a (p ^ α) x ∣[(2 : ℤ)] w851535 (M / p ^ α) =
        ZMod.stdAddChar (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _)) • w817407 a (p ^ α) x := by
    have h1 := w375591 hM hh hf (x : ZMod (p ^ α)) (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _))
    rw [w036682 x, Units.inv_mul_cancel_right, ModularForm.SL_smul_slash, smul_comm] at h1
    exact smul_right_injective _ ht h1
  have hR1 : w817407 a (p ^ α) 1 ≠ 0 := fun h0 ↦ by
    have e1 := w382309.v525716 (w221876 1) (fun τ ↦ w785079 hf 1 τ) 1
    rw [w382309.v525716 (w221876 1) (c := fun _ ↦ 0) (fun τ ↦ by simp [h0, hasSum_zero]) 1] at e1
    simp [hE.2.1] at e1
  have hsum : ∑ y, c y = 1 := by
    have h1 := w411992 a M (p ^ α) 1
    simp only [fun y ↦ (by simpa using w036682 1 y : w705363 a M (p ^ α) 1 y =
      c y • w817407 a (p    ^ α) 1), ← Finset.sum_smul] at h1
    have h3 : ((∑ y, c y) - 1) • w817407 a (p ^ α) 1 = 0 := by
      rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hR1)
  obtain ⟨t0, -, w846707⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  by_cases hu : IsUnit t0
  · exact ⟨hu.unit, by simpa using w022294 1 t0 w846707⟩
  exfalso
  obtain ⟨w, hw⟩ : p ∣ t0.val := not_not.mp fun hpn ↦
    hu (ZMod.natCast_zmod_val t0 ▸ w568988 hp hpn)
  have hz : ((p ^ α / p : ℕ) : ZMod (p ^ α)) * t0 = 0 := by
    rw [← ZMod.natCast_zmod_val t0, hw, ← Nat.cast_mul, ← mul_assoc,
      Nat.div_mul_cancel hpq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hfix (x : ZMod (p ^ α)) :
      w817407 a (p ^ α) x ∣[(2 : ℤ)] (w851535 (M / p ^ α) ^ (p ^ α / p)) =
        w817407 a (p ^ α) x := by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      rw [w373799 (w022294 u t0 w846707), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        ← mul_assoc, hz, zero_mul, AddChar.map_zero_eq_one, one_smul]
    · simp [w521325 hp hap hx]
  have w462571 : w851535 (M / p ^ α) ^ (p ^ α / p) = w851535 (M / p) := by
    rw [w495252]
    congr 1
    obtain ⟨m, hm⟩ := w780477
    obtain ⟨r, hr⟩ := hpq
    rw [hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne _)), hr,
      Nat.mul_div_cancel_left _ hp.pos, mul_assoc, Nat.mul_div_cancel_left _ hp.pos, mul_comm]
  have hfv : (f : ℍ → ℂ) ∣[(2 : ℤ)] w851535 (M / p) = f := by
    rw [← w659159 (h := p ^ α) hf, ← w462571, SlashAction.sum_slash]
    exact Finset.sum_congr rfl fun x _ ↦ hfix x
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {γ | (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f}
      mul_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [SlashAction.slash_mul, hx, hy]
      one_mem' := SlashAction.slash_one _ _
      inv_mem' := fun {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        conv_lhs => rw [← hx]
        rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have hle : Gamma0 (M / p) ≤ S := by
    rw [← w903318 (M / p) p hp, Nat.mul_div_cancel' w729626]
    refine sup_le (fun γ hγ ↦ ?_) (Subgroup.zpowers_le.mpr hfv)
    change (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  exact hL.2.2 p hp w729626 (w959579 M (M / p) f a hM (Nat.div_pos (Nat.le_of_dvd hM w729626) hp.pos) hf
    fun γ hγ ↦ hle hγ)

end w387988
