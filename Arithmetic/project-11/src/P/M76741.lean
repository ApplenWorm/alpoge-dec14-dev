import P.M27940
import P.M81306
import P.M70909
import P.M25719
import P.M85731

noncomputable section

namespace w403962.w487073.v801307

open w357961 w357961.w560388.w846893 MvPolynomial w759676

section w546284
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem w094907 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    w199037 p (fun _ : ι => m + 1) K F ∈ w271546 p _ K τ (t₀ * F.totalDegree) :=
  w403962.w564828.w094907 m F τ t₀ ht hτ

theorem w786542 (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    w199037 p (fun _ : ι => m + 1) K (X l) ∈ w271546 p _ K τ (τ l) := by
  simpa using w094907 (p := p) (K := K) m (X l) τ (τ l) hl
    fun l' hl' => by rw [vars_X, Finset.mem_singleton] at hl'; rw [hl']

end w546284

section frobenius
variable {p : ℕ} [Fact p.Prime]

def w479697 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem w708696 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    w479697 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem w601720 {ι γ : Type} (m : ℕ) (y : γ → ι)
    (P : MvPolynomial γ (WittVector p K)) :
    w479697 (v129527 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : ι => m + 1) K (y l)) P) =
      w199037 p (fun _ : ι => m + 1) K (rename y (map (w479697 K m) P)) := by
  have h : (w479697 (v129527 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => w317477 p (fun _ : ι => m + 1) K (y l)) =
      (w199037 p (fun _ : ι => m + 1) K).toRingHom.comp
        ((rename y).toRingHom.comp (map (w479697 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, w708696,
        WittVector.map_coeff, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, w199037,
        aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', w708696, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, w199037, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

end frobenius

section w993968
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w923681 {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → v129527 K dep)
    (b : ι' → ℝ) (h : ∀ i ∈ S, f i ∈ w271546 p dep K ω (b i)) :
    ∏ i ∈ S, f i ∈ w271546 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w531832 (p := p) (dep := dep) (K := K) (ω := ω) le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact w294710 (h j (Finset.mem_insert_self j S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w615887 {M : Submodule K (v129527 K dep)} {x y : v129527 K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ w271546 p dep K 1 c) (hy : y ∈ w271546 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
    x ^ E - y ^ E ∈ M * w271546 p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ w271546 p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine w364079 ?_ (w294710 (w539713 hx i) (w539713 hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem w207868 {ι' : Type} {M : Submodule K (v129527 K dep)} (S : Finset ι')
    (f g : ι' → v129527 K dep) {c s : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ w271546 p dep K 1 c)
    (hg : ∀ i ∈ S, g i ∈ w271546 p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * w271546 p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * w271546 p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have w044020 : ∏ i ∈ S, g i ∈ w271546 p dep K 1 (S.card * c) := by
      have := w923681 S g (fun _ => c) fun i hi => hg i (Finset.mem_insert_of_mem hi)
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    rw [show f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i by ring]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem (w585190 le_rfl ?_ (w070643
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (hf j (Finset.mem_insert_self j S))))
      (w585190 le_rfl ?_
        (w070643 (hfg j (Finset.mem_insert_self j S)) w044020)) <;>
      · push_cast
        linarith

theorem w407040 {M : Submodule K (v129527 K dep)} {y : v129527 K dep} {s t : ℝ}
    (hy : y ∈ M * w271546 p dep K 1 s) :
    Submodule.span K {y} * w271546 p dep K 1 t ≤ M * w271546 p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (w070643 hy hb)

private theorem w991433 {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (v129527 K dep)) (N Z : Submodule K (v129527 K dep)) (g : ι' → v129527 K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ w271546 p dep K 1 c₁) (hg : ∀ i, g i ∈ w271546 p dep K 1 c₂)
    (w512847 : ∀ q : ι' → v129527 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → v129527 K dep, (∀ i, z i ∈ w271546 p dep K 1 c₁) →
      (∀ i ∈ S, z i ∈ (V i ⊔ N) * w271546 p dep K 1 c) → (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈
        (Z ⊔ N) * w271546 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  classical
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    exact w127800 (by simpa using hA)
      (Submodule.mem_sup_left (w512847 z fun i => hz i (Finset.notMem_empty i)))
  | insert j S hj ih =>
    intro z hz₁ w055033 hzV
    let w433116 : v129527 K dep → v129527 K dep := fun y => ∏ i, g i * Function.update z j y i
    have w220781 : ∀ y, w433116 y = y * w433116 1 := by
      have h : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
          ∏ i ∈ Finset.univ.erase j, g i * z i := fun w =>
        Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      intro y
      simp only [w433116, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, h]
      ring
    have hφ : w433116 1 ∈ w271546 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := w923681 Finset.univ (fun i => g i * Function.update z j 1 i)
        (fun _ => c₂ + c₁) fun i _ => w294710 (hg i) (by
          rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact w531832 hc₁
          · rw [Function.update_of_ne hij]; exact hz₁ i)
      rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]; push_cast; ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have hz : ∏ i, g i * z i = z j * w433116 1 := by
      rw [← w220781]; simp only [w433116, Function.update_eq_self]
    rw [hz]
    refine Submodule.mul_induction_on (C := fun y => y * w433116 1 ∈
        (Z ⊔ N) * w271546 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
      (w055033 j (Finset.mem_insert_self j S)) (fun v w573381 b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 w573381
      have h1 : v₁ * w433116 1 ∈
          (Z ⊔ N) * w271546 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
        rw [← w220781]
        refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hV i hv₁
          · rw [Function.update_of_ne hij]; exact hz₁ i
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
          exact w055033 i (Finset.mem_insert_of_mem hi)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hv₁
          · rw [Function.update_of_ne hij]
            exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
      have h2 : n₁ * w433116 1 ∈ (Z ⊔ N) * w271546 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
        w585190 le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
      rw [show (v₁ + n₁) * b * w433116 1 = v₁ * w433116 1 * b + n₁ * w433116 1 * b by ring]
      refine add_mem (w585190 le_rfl ?_ (w070643 h1 hb))
        (w585190 le_rfl ?_ (w070643 h2 hb)) <;>
        rw [hcard] <;> linarith
    · rw [add_mul]
      exact add_mem hx hy

theorem w397001 {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (v129527 K dep)) (N Z : Submodule K (v129527 K dep)) (g z : ι' → v129527 K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ w271546 p dep K 1 c₁) (hg : ∀ i, g i ∈ w271546 p dep K 1 c₂)
    (w512847 : ∀ q : ι' → v129527 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * w271546 p dep K 1 c) (hz₁ : ∀ i, z i ∈ w271546 p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * w271546 p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := w991433 V N Z g hc hc₁ hc₂ hV hg w512847 Finset.univ z hz₁
    (fun i _ => hz i) (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  exact w585190 le_rfl (le_of_eq (by ring)) h

end w993968

section w033017
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem w372345 {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    w128597 p K (m + 1) (β := β) den =
      w199037 p _ K (rename Sum.inl (map (w479697 K m) den)) := by
  rw [← w601720 m Sum.inl den, w708696, w128597, w092630,
    MvPolynomial.algebraMap_eq, Nat.add_sub_cancel, coe_eval₂Hom]

omit [Fact p.Prime] [CharP K p] in
theorem w264736 {α β : Type} (n : ℕ) (a : α) :
    w072006 p K n (β := β) a = w199037 p _ K (X (.inl a)) := by
  rw [w072006, w199037, aeval_X]

end w033017

theorem w889084 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

end w403962.w487073.v801307
