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
theorem w963817 (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : v089970 W (s * t) x = v089970 W s (v089970 W t x) := by
  ext m
  simp only [w830422, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem w536719 (e : ι ≃ κ) (x : ι → W) : v089970 W (w223589 R e) x = x ∘ e.symm := by
  ext k
  rw [w830422, Finset.sum_eq_single (e.symm k)]
  · simp [w223589]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, e.symm_apply_apply])
    simp [w223589, this]
  · simp

omit [Fintype κ] [Fintype κ'] in
theorem w458368 (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    v089970 W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (v089970 W t (x ∘ .inl)) (v089970 W t' (x ∘ .inr)) := by
  ext (k | k) <;> simp [w830422]

theorem w655294 (x : ι ⊕ κ → W) : v089970 W (w837720 R (w179921 ι κ)) x = x ∘ .inl := by
  ext i
  rw [w830422, Finset.sum_eq_single (.inl i)]
  · simp [w179921]
  · intro j _ hj
    simp [w179921, hj]
  · simp

omit [Fintype ι] in
theorem w830084 (x : κ → W) : v089970 W (w837720 R (w788089 ι κ)) x = Sum.elim (fun _ => 0) x := by
  ext (i | k)
  · simp [w830422, w788089]
  · rw [w830422, Finset.sum_eq_single k]
    · simp [w788089]
    · intro j _ hj
      simp [w788089, hj.symm]
    · simp
end w696799

omit [Fintype ι] in
theorem w208474 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem v501117 {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, v089970 A.M.W t x = y := Submodule.mem_map

theorem w805911 {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (v639631 e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [v501117]
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [w536719]
    convert hx using 1
    ext i; simp
  · rw [w536719]
    ext k; simp

theorem w081799 {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (w550236 S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem w799330 {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [← w830084 (R := ℚ)]; rfl

theorem w113936 {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (w771921 S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [v501117]
  refine ⟨?_, fun ⟨z, h⟩ => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ .inr, ?_⟩
    rwa [w655294, Sum.elim_comp_inl_inr]
  · rw [w655294]; rfl

omit [Fintype κ] in
theorem v048871 [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : A.M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem w380618 {U : ι → A.M.Sub Unit} {y} : y ∈ (w904492.w264436 U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  rw [w904492.w264436, v048871]
  refine forall_congr' fun j => ?_
  have : v089970 A.M.W (fun (_ : Unit) i => open Classical in if i = j then (1 : ℚ) else 0) y = fun _ => y j := by
    funext u
    refine (w830422 _ y u).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [← this]; rfl

theorem w096767 (S : A.M.Sub ι) : v639631 (.refl ι) S = S := w208474 fun _ => w805911

theorem w513568 (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : v639631 f (v639631 e S) = v639631 (e.trans f) S :=
  w208474 fun _ => by simp only [w805911]; rfl

theorem w835936 (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    v639631 (e.sumCongr f) (w550236 S S') = w550236 (v639631 e S) (v639631 f S') :=
  w208474 fun _ => by simp only [w805911, w081799]; rfl

theorem w190188 (S : A.M.Sub ι) (S' : A.M.Sub κ) : v639631 (.sumComm ι κ) (w550236 S S') = w550236 S' S :=
  w208474 fun _ => by simp only [w805911, w081799]; exact and_comm

theorem w465866 (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    v639631 (.sumAssoc ι κ μ) (w550236 (w550236 S S') S'') = w550236 S (w550236 S' S'') :=
  w208474 fun _ => by simp only [w805911, w081799]; exact and_assoc

theorem w908293 [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : v639631 (.emptySum ι κ) (w550236 S S') = S' :=
  w208474 fun y => by
    simp only [w805911, w081799]
    refine and_iff_right_of_imp fun _ => ?_
    convert S.1.zero_mem using 1

theorem w778425 (U : A.M.Sub Unit) : w904492.w264436 (fun _ : Unit => U) = U :=
  w208474 fun y => by rw [w380618]; exact ⟨fun h => h (), fun h _ => h⟩

theorem w558624 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    w904492.w264436 (Sum.elim U U') = w550236 (w904492.w264436 U) (w904492.w264436 U') :=
  w208474 fun y => by simp only [w380618, w081799, Sum.forall]; rfl

theorem w325085 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : w373349 (s * t) S = w373349 s (w373349 t S) := by
  have h : w837720 ℚ (s * t) = w837720 ℚ s * w837720 ℚ t := Matrix.map_mul (f := Int.castRingHom ℚ)
  refine w208474 fun y => ?_
  simp only [v501117, h, w963817]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩⟩

theorem w976531 [DecidableEq ι] (S : A.M.Sub ι) : w373349 (1 : Matrix ι ι ℤ) S = S := by
  have h (x : ι → A.M.W) : v089970 A.M.W (w837720 ℚ (1 : Matrix ι ι ℤ)) x = x := by
    ext i; simp [w830422, Matrix.one_apply]
  exact w208474 fun y => by simp only [v501117, h, exists_eq_right]

theorem w512942 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : w373349 (q • t) S = w373349 t S := by
  have h (x : ι → A.M.W) : v089970 A.M.W (w837720 ℚ (q • t)) x = v089970 A.M.W (w837720 ℚ t) ((q : ℚ) • x) := by
    ext k; simp [w830422, smul_smul, mul_comm]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine w208474 fun y => ?_
  simp only [v501117, h]
  refine ⟨fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem _ hx, e⟩, fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem (q : ℚ)⁻¹ hx, ?_⟩⟩
  rwa [smul_inv_smul₀ hq']

theorem w469532 (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    w373349 (t.submatrix f.symm id) S = v639631 f (w373349 t S) := by
  refine w208474 fun y => ?_
  rw [w805911, v501117, v501117]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  change v089970 A.M.W (w837720 ℚ t) x ∘ f.symm = y ↔ _
  rw [Equiv.comp_symm_eq]

theorem w554318 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    w373349 (Matrix.fromBlocks t 0 0 t') (w550236 S S') = w550236 (w373349 t S) (w373349 t' S') := by
  have h : w837720 ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (w837720 ℚ t) 0 0 (w837720 ℚ t') := by
    simp [Matrix.fromBlocks_map]
  refine w208474 fun y => ?_
  simp only [v501117, w081799, h, w458368]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨_, h₁, rfl⟩, _, h₂, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, x', hx', e'⟩
    refine ⟨Sum.elim x x', ⟨hx, hx'⟩, ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, e, e', Sum.elim_comp_inl_inr]

theorem w564133 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    w771921 (v639631 (.sumSumSumComm ι κ ι' κ') (w550236 X Y)) = w550236 (w771921 X) (w771921 Y) := by
  refine w208474 fun y => ?_
  simp only [w113936, w805911, w081799]
  have e₁ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (y ∘ .inl) (z ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (y ∘ .inr) (z ∘ .inr) := by ext (i | i) <;> rfl
  simp only [e₁, e₂]
  exact ⟨fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩, fun ⟨⟨z, h⟩, z', h'⟩ => ⟨Sum.elim z z', h, h'⟩⟩

theorem w608468 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (v639631 (.sumSumSumComm ι κ ι' κ') (w550236 X Y)) = w550236 (flat X) (flat Y) := by
  refine w208474 fun y => ?_
  simp only [w799330, w805911, w081799]
  have e₁ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (fun _ => 0) (y ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (fun _ => 0) (y ∘ .inr) := by ext (i | i) <;> rfl
  rw [e₁, e₂]

theorem w725683 (S : A.M.Sub ι) (S' : A.M.Sub κ) : w550236 S S' =
    S.v663963 (w837720 ℚ (w179921 ι κ)) ⊓ S'.v663963 (w837720 ℚ (w179921 κ ι) * w223589 ℚ (.sumComm ι κ)) := by
  refine w208474 fun y => ?_
  change _ ↔ v089970 A.M.W _ y ∈ S.1 ∧ v089970 A.M.W _ y ∈ S'.1
  rw [w963817, w536719, w655294, w655294]
  rfl

theorem w726016 (φ : A.M.tov747052.Hom A.M.tov747052) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (w550236 S S') = w550236 (φ.app ι S) (φ.app κ S') := by
  rw [w725683, w725683, map_inf, φ.w884161, φ.w884161]

theorem w827549 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.v968609 S) : 0 ≤ A.v918804 t S := by
  rw [w604224 (w537740 t h)]; exact ENNReal.toReal_nonneg

theorem w628050 (g : w354531 v642603) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.v918804 t ((A.act.hom g).app ι S) = A.v918804 t S := by
  simp only [v918804, w868590, w655422]

theorem w166677 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.v918804 (t.submatrix f.symm e.symm) (v639631 e S) = A.v918804 t S := by
  simp only [v918804, w868590, w018713]

theorem w103092 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.v968609 S)
    (h' : A.v968609 S') : A.v918804 (Matrix.fromBlocks t 0 0 t') (w550236 S S') = A.v918804 t S + A.v918804 t' S' := by
  rw [w604224 (w537740 _ (w999643 h h')), w604224 (w537740 _ h), w604224 (w537740 _ h'),
    ← ENNReal.toReal_add (w537740 _ h) (w537740 _ h')]
  simp only [w752167, w370578, mul_add, ENNReal.tsum_add]

theorem w342979 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.v968609 S) :
    A.v918804 (s * t) S ≤ A.v918804 s (w373349 t S) + A.v918804 t S := by
  have h' : A.v968609 (w373349 t S) := w807091 _ h
  rw [w604224 (w537740 _ h), w604224 (w537740 _ h), w604224 (w537740 _ h'),
    ← ENNReal.toReal_add (w537740 _ h') (w537740 _ h)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨w537740 _ h', w537740 _ h⟩) ?_
  simp only [w752167, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact w919458 ℓ s t S

theorem w270266 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    w322504.w553964 (w373349 t S) = w322504.w553964 S := by
  classical
  have le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
      w322504.w553964 (w373349 t S) ≤ w322504.w553964 S := by
    rw [w322504.w361357 (w837720 ℚ t) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have w557112 : (t.conjTranspose * t).det ≠ 0 := fun h => by
    obtain ⟨v, w573381, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h0
    exact w573381 (ht (h0.trans (Matrix.mulVec_zero t).symm))
  have hS : w373349 ((t.conjTranspose * t).adjugate * t.conjTranspose) (w373349 t S) = S := by
    rw [← w325085, Matrix.mul_assoc, Matrix.adjugate_mul, w512942 w557112, w976531]
  have h := le ((t.conjTranspose * t).adjugate * t.conjTranspose) (w373349 t S)
  rw [hS] at h
  exact (le t S).antisymm h

theorem w146162 {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.v968609 S) : A.v918804 ((q : ℤ) • t) S = A.v918804 t S + w322504.w553964 S * Real.log q := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have h0 : 0 ≤ w322504.w553964 S * Real.log q :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by exact_mod_cast hq))
  rw [w604224 (w537740 _ h), w604224 (w537740 _ h), w525198 hq', w270266 ht,
    ENNReal.toReal_add (w537740 _ h) ENNReal.ofReal_ne_top, Int.cast_natCast, Nat.abs_cast,
    ENNReal.toReal_ofReal h0]

end w357961.w773256
