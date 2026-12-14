module
public import P.M50779
public import P.M66127

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w773256
open v746865

variable {A : v746865} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section w696799
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem w830422 (t : Matrix κ ι R) (x : ι → W) (k : κ) : v089970 W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem w963817 (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : v089970 W (s * t) x = v089970 W s (v089970 W t x) :=
  w357961.w963817 s t x

omit [Fintype κ] in
theorem w536719 (e : ι ≃ κ) (x : ι → W) : v089970 W (w223589 R e) x = x ∘ e.symm := by
  funext k
  rw [w357961.w830422, Finset.sum_eq_single (e.symm k) (fun i _ hi => ?_) (by simp)]
  · simp [w223589]
  · simp [w223589, show e i ≠ k from fun h => hi (by rw [← h, e.symm_apply_apply])]

omit [Fintype κ] [Fintype κ'] in
theorem w458368 (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    v089970 W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (v089970 W t (x ∘ .inl)) (v089970 W t' (x ∘ .inr)) := by
  rw [w357961.w458368]; simp; rfl

theorem w655294 (x : ι ⊕ κ → W) : v089970 W (w837720 R (w179921 ι κ)) x = x ∘ .inl := by
  funext i; simp [w357961.w830422, w837720, w179921]

omit [Fintype ι] in
theorem w830084 (x : κ → W) : v089970 W (w837720 R (w788089 ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  rcases j with i | k
  · simp [w357961.w830422, w837720, w788089]
  · rw [w357961.w830422, Finset.sum_eq_single k (fun k' _ h => by simp [w837720, w788089, Ne.symm h]) (by simp)]
    simp [w837720, w788089]
end w696799

omit [Fintype ι] in
theorem w208474 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (SetLike.ext h)

theorem v501117 {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, v089970 A.M.W t x = y := Submodule.mem_map

private theorem v205885 {t : Matrix κ ι ℚ} {S : A.M.Sub κ} {y} :
    y ∈ (S.v663963 t).1 ↔ v089970 A.M.W t y ∈ S.1 := Submodule.mem_comap

private theorem v695908 {S S' : A.M.Sub ι} {y} : y ∈ (S ⊓ S').1 ↔ y ∈ S.1 ∧ y ∈ S'.1 := Iff.rfl

theorem w805911 {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (v639631 e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [v501117]
  simp only [w536719]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, fun h => ⟨y ∘ e, h, by funext k; simp⟩⟩
  convert hx using 1; subst hxy; funext i; simp

theorem w081799 {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (w550236 S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem w799330 {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [flat, v205885, w830084]

theorem w113936 {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (w771921 S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [w771921, v501117]
  simp only [w655294]
  exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x ∘ .inr, by rwa [← hxy, Sum.elim_comp_inl_inr]⟩,
    fun ⟨z, hz⟩ => ⟨_, hz, Sum.elim_comp_inl y z⟩⟩

omit [Fintype κ] in
theorem v048871 [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => trivial
  | insert j T _ ih => rw [Finset.inf_insert]; exact ⟨h j, ih⟩

theorem w380618 {U : ι → A.M.Sub Unit} {y} : y ∈ (w904492.w264436 U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  classical
  rw [w904492.w264436, v048871]
  refine forall_congr' fun j => ?_
  change v089970 A.M.W _ y ∈ (U j).1 ↔ _
  convert Iff.rfl using 3
  change y j = ∑ i, (if i = j then (1 : ℚ) else 0) • y i
  rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp)]; simp

theorem w096767 (S : A.M.Sub ι) : v639631 (.refl ι) S = S :=
  w208474 fun y => by rw [w805911]; rfl

theorem w513568 (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : v639631 f (v639631 e S) = v639631 (e.trans f) S :=
  w208474 fun y => by rw [w805911, w805911, w805911]; rfl

theorem w835936 (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    v639631 (e.sumCongr f) (w550236 S S') = w550236 (v639631 e S) (v639631 f S') :=
  w208474 fun y => by rw [w805911, w081799, w081799, w805911, w805911]; rfl

theorem w190188 (S : A.M.Sub ι) (S' : A.M.Sub κ) : v639631 (.sumComm ι κ) (w550236 S S') = w550236 S' S :=
  w208474 fun y => by rw [w805911, w081799, w081799]; exact and_comm

theorem w465866 (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    v639631 (.sumAssoc ι κ μ) (w550236 (w550236 S S') S'') = w550236 S (w550236 S' S'') :=
  w208474 fun y => by rw [w805911, w081799, w081799, w081799, w081799]; exact and_assoc

theorem w908293 [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : v639631 (.emptySum ι κ) (w550236 S S') = S' := by
  refine w208474 fun y => ?_
  rw [w805911, w081799, show (y ∘ Equiv.emptySum ι κ) ∘ Sum.inl = 0 from funext fun i => isEmptyElim i]
  exact (and_iff_right S.1.zero_mem).trans (iff_of_eq (congrArg (· ∈ S'.1) (funext fun k => by simp)))

theorem w778425 (U : A.M.Sub Unit) : w904492.w264436 (fun _ : Unit => U) = U :=
  w208474 fun y => by rw [w380618]; exact ⟨fun h => h (), fun h _ => h⟩

theorem w558624 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    w904492.w264436 (Sum.elim U U') = w550236 (w904492.w264436 U) (w904492.w264436 U') :=
  w208474 fun y => by rw [w380618, w081799, w380618, w380618, Sum.forall]; rfl

theorem w325085 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : w373349 (s * t) S = w373349 s (w373349 t S) :=
  w208474 fun y => by
    have hc : w837720 ℚ (s * t) = w837720 ℚ s * w837720 ℚ t := by ext m i; simp [w837720, Matrix.mul_apply]
    simp only [w373349, v501117, hc, w357961.w963817]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, hz⟩, h⟩ => ⟨x, hx, hz ▸ h⟩⟩

theorem w976531 [DecidableEq ι] (S : A.M.Sub ι) : w373349 (1 : Matrix ι ι ℤ) S = S := by
  have hc : w837720 ℚ (1 : Matrix ι ι ℤ) = 1 := by ext i j; simp [w837720, Matrix.one_apply]
  refine w208474 fun y => ?_
  rw [w373349, hc, v501117]
  simp only [w357961.v834731]
  exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun h => ⟨y, h, rfl⟩⟩

omit [Fintype ι] [Fintype κ] in
private theorem w001258 (q : ℤ) (t : Matrix κ ι ℤ) : w837720 ℚ (q • t) = (q : ℚ) • w837720 ℚ t := by
  ext k i; simp [w837720]

theorem w512942 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : w373349 (q • t) S = w373349 t S := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine w208474 fun y => ?_
  simp only [w373349, v501117, w001258, w357961.w744018]
  refine ⟨fun ⟨x, hx, h⟩ => ⟨(q : ℚ) • x, S.1.smul_mem _ hx, by rw [← h, LinearMap.map_smul]⟩,
    fun ⟨x, hx, h⟩ => ⟨(q : ℚ)⁻¹ • x, S.1.smul_mem _ hx, ?_⟩⟩
  rw [← h, LinearMap.map_smul, smul_smul, mul_inv_cancel₀ hq', one_smul]

theorem w469532 (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    w373349 (t.submatrix f.symm id) S = v639631 f (w373349 t S) := by
  refine w208474 fun y => ?_
  rw [w805911, w373349, w373349, v501117, v501117]
  have hact (x : ι → A.M.W) : v089970 A.M.W (w837720 ℚ (t.submatrix f.symm id)) x = v089970 A.M.W (w837720 ℚ t) x ∘ f.symm :=
    funext fun k => by simp [w357961.w830422, w837720]
  simp only [hact]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [← h]; funext k; simp⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [h]; funext k; simp⟩⟩

theorem w554318 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    w373349 (Matrix.fromBlocks t 0 0 t') (w550236 S S') = w550236 (w373349 t S) (w373349 t' S') := by
  refine w208474 fun y => ?_
  have hc : w837720 ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (w837720 ℚ t) 0 0 (w837720 ℚ t') := by
    simp [w837720, Matrix.fromBlocks_map]
  simp only [w373349, hc, v501117, w081799, w458368]
  refine ⟨fun ⟨x, ⟨hx, hx'⟩, h⟩ => ⟨⟨_, hx, by rw [← h]; rfl⟩, _, hx', by rw [← h]; rfl⟩, ?_⟩
  rintro ⟨⟨a, ha, hay⟩, b, hb, hby⟩
  refine ⟨Sum.elim a b, ⟨ha, hb⟩, funext fun k => ?_⟩
  rcases k with k | k
  exacts [congrFun hay k, congrFun hby k]

theorem w564133 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    w771921 (v639631 (.sumSumSumComm ι κ ι' κ') (w550236 X Y)) = w550236 (w771921 X) (w771921 Y) := by
  refine w208474 fun y => ?_
  simp only [w113936, w805911, w081799]
  constructor
  · rintro ⟨z, hX, hY⟩
    refine ⟨⟨z ∘ .inl, ?_⟩, z ∘ .inr, ?_⟩
    exacts [by convert hX using 1; funext a; rcases a with a | a <;> rfl,
      by convert hY using 1; funext a; rcases a with a | a <;> rfl]
  · rintro ⟨⟨z, hz⟩, z', hz'⟩
    refine ⟨Sum.elim z z', ?_, ?_⟩
    exacts [by convert hz using 1; funext a; rcases a with a | a <;> rfl,
      by convert hz' using 1; funext a; rcases a with a | a <;> rfl]

theorem w608468 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (v639631 (.sumSumSumComm ι κ ι' κ') (w550236 X Y)) = w550236 (flat X) (flat Y) := by
  refine w208474 fun y => ?_
  simp only [w799330, w805911, w081799]
  refine and_congr (iff_of_eq (congrArg (· ∈ X.1) ?_)) (iff_of_eq (congrArg (· ∈ Y.1) ?_)) <;>
    funext a <;> rcases a with a | a <;> rfl

theorem w725683 (S : A.M.Sub ι) (S' : A.M.Sub κ) : w550236 S S' =
    S.v663963 (w837720 ℚ (w179921 ι κ)) ⊓ S'.v663963 (w837720 ℚ (w179921 κ ι) * w223589 ℚ (.sumComm ι κ)) := by
  refine w208474 fun y => ?_
  rw [w081799, v695908, v205885, v205885, w963817, w536719, w655294, w655294]
  rfl

theorem w726016 (φ : A.M.tov747052.Hom A.M.tov747052) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (w550236 S S') = w550236 (φ.app ι S) (φ.app κ S') := by
  rw [w725683, w725683, map_inf, φ.w884161, φ.w884161]

theorem w827549 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.v968609 S) : 0 ≤ A.v918804 t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem w628050 (g : w354531 v642603) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.v918804 t ((A.act.hom g).app ι S) = A.v918804 t S := by
  simp only [v746865.v918804, v746865.w868590, v746865.w655422]

theorem w166677 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.v918804 (t.submatrix f.symm e.symm) (v639631 e S) = A.v918804 t S := by
  simp only [v746865.v918804, v746865.w868590, v746865.w018713]

theorem w103092 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.v968609 S)
    (h' : A.v968609 S') : A.v918804 (Matrix.fromBlocks t 0 0 t') (w550236 S S') = A.v918804 t S + A.v918804 t' S' := by
  have h₁ := v746865.w537740 t h; have h₂ := v746865.w537740 t' h'
  rw [v746865.v918804, v746865.v918804, v746865.v918804, ← (v746865.w337974 h₁).tsum_add (v746865.w337974 h₂)]
  refine tsum_congr fun ℓ => ?_
  rw [v746865.w868590, v746865.w868590, v746865.w868590, v746865.w370578,
    ENNReal.toReal_add (v746865.w892656 ℓ h₁) (v746865.w892656 ℓ h₂), mul_add]

theorem w342979 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.v968609 S) :
    A.v918804 (s * t) S ≤ A.v918804 s (w373349 t S) + A.v918804 t S := by
  have h₁ := v746865.w537740 t h; have h₂ := v746865.w537740 s (w807091 (w837720 ℚ t) h)
  have h₃ := v746865.w537740 (s * t) h
  have hle : A.w752167 (s * t) S ≤ A.w752167 s (w373349 t S) + A.w752167 t S := by
    rw [v746865.w752167, v746865.w752167, v746865.w752167, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun ℓ => by rw [← mul_add]; gcongr; exact v746865.w919458 ℓ s t S
  rw [v746865.w604224 h₁, v746865.w604224 h₂, v746865.w604224 h₃, ← ENNReal.toReal_add h₂ h₁]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₂, h₁⟩) hle

private theorem v901594 [DecidableEq ι] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ s : Matrix ι κ ℤ, s * t = (t.transpose * t).det • (1 : Matrix ι ι ℤ) ∧ (t.transpose * t).det ≠ 0 := by
  refine ⟨(t.transpose * t).adjugate * t.transpose, by rw [Matrix.mul_assoc, Matrix.adjugate_mul], fun h0 => ?_⟩
  obtain ⟨v, w573381, w405861⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have htv : t.mulVec v = 0 := by
    have h := congrArg (dotProduct v) w405861
    rw [dotProduct_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    exact dotProduct_self_eq_zero.1 h
  exact w573381 (ht (by rw [htv, Matrix.mulVec_zero]))

theorem w270266 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    w322504.w553964 (w373349 t S) = w322504.w553964 S := by
  classical
  obtain ⟨s, hst, hq⟩ := v901594 ht
  set q := (t.transpose * t).det
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hinv : ((q : ℚ)⁻¹ • w837720 ℚ s) * w837720 ℚ t = 1 := by
    have h1 : w837720 ℚ s * w837720 ℚ t = (q : ℚ) • 1 := by
      ext i j; simpa [w837720, Matrix.mul_apply, Matrix.one_apply] using congrArg (fun m => (m i j : ℚ)) hst
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have w441061 : (v747052.Sub.v663963 (w837720 ℚ t) ⊥ : A.M.Sub ι) = ⊥ := w208474 fun x => by
    rw [v205885]
    refine ⟨fun h => (Submodule.mem_bot ℚ).2 ?_, fun h => by rw [(Submodule.mem_bot ℚ).1 h, map_zero]; exact zero_mem _⟩
    rw [← w357961.v834731 (R := ℚ) x, ← hinv, w357961.w963817, (Submodule.mem_bot ℚ).1 h, map_zero]
  conv_rhs => rw [w322504.w361357 (w837720 ℚ t) S]
  rw [w441061, inf_bot_eq, w322504.w629957, add_zero]

theorem w146162 {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.v968609 S) : A.v918804 ((q : ℤ) • t) S = A.v918804 t S + w322504.w553964 S * Real.log q := by
  have w190203 : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)
  have h₁ := v746865.w537740 t h; have h₂ := v746865.w537740 ((q : ℤ) • t) h
  have hpos : 0 ≤ w322504.w553964 (w373349 t S) * Real.log |((q : ℤ) : ℝ)| :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by simp; exact_mod_cast hq))
  rw [v746865.w604224 h₁, v746865.w604224 h₂, v746865.w525198 w190203, ENNReal.toReal_add h₁ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hpos, w270266 ht]
  simp

end w357961.w773256
