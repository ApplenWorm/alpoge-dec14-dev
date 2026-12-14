module
public import P.M28047
public import P.M29971
public import P.M21827

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w740849
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.V.v801307 w439130.w966260.w249689

namespace w388873

section w546284
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def w553746 (m : ℕ) (l : ι) : v973332 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem w068503 (m : ℕ) (l : ι) :
    (w317477 p (fun _ : ι => m + 1) K l).coeff 0 = X (w553746 m l) := by
  simp only [w317477, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem w075015 (m : ℕ) (l : ι) :
    w199037 p (fun _ : ι => m + 1) K (X l) = X (w553746 m l) ^ p ^ m := by
  rw [w199037, aeval_X, w068503, Nat.add_sub_cancel]
  try rfl

theorem w296909 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * w269440 p (w553746 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [w269440, w553746, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem w094907 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    w199037 p (fun _ : ι => m + 1) K F ∈ w271546 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine w606670.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := w846084.w182281
    (f := fun l => (w553746 m l)) (e := fun _ => p ^ m)
    (fun l => w075015 m l) hb
  have hw : v957260 p τ (w846084.up (fun l => (w553746 m l))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    w846084.w720822 (fun l => w296909 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end w546284

section frobenius
variable {p : ℕ} [Fact p.Prime]

def w280455 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem w567809 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    w280455 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem w244309 {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    w280455 (v129527 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : ι => m + 1) K (y l)) P) =
      w199037 p (fun _ : ι => m + 1) K (rename y (map (w280455 K m) P)) := by
  have h : (w280455 (v129527 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => w317477 p (fun _ : ι => m + 1) K (y l)) =
      (w199037 p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (w280455 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, w567809, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, w199037, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', w567809, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, w199037, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem w372345 {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    w445050 p K (m + 1) (β := β) den = w199037 p _ K (rename Sum.inl (map (w280455 K m) den)) := by
  rw [← w244309 m Sum.inl den, w567809, w445050, w092630, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem w264736 {α β : Type} (n : ℕ) (a : α) : w397321 p K n (β := β) a = w199037 p _ K (X (.inl a)) := by
  rw [w397321, w199037, aeval_X]

theorem w889084 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem w786542 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    w199037 p (fun _ : ι => m + 1) K (X l) ∈ w271546 p _ K τ (τ l) := by
  have h := w094907 (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius


section w993968
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w923681 {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → v129527 K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ w271546 p dep K ω (b i)) : ∏ i ∈ S, f i ∈ w271546 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact w860551 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact w294710 (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w615887 {M : Submodule K (v129527 K dep)} {x y : v129527 K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ w271546 p dep K 1 c)
    (hy : y ∈ w271546 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * w271546 p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ w271546 p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine w896042 ?_ (w294710 (w539713 hx i) (w539713 hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem w077582 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → v129527 K dep) (j : ι') (y : v129527 K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Function.update_self, Function.update_self]
  have w220781 : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
      ∏ i ∈ Finset.univ.erase j, g i * z i :=
    fun w => Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [w220781, w220781]
  ring

theorem w991433 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (v129527 K dep))
    (N Z : Submodule K (v129527 K dep)) (g : ι' → v129527 K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ w271546 p dep K 1 c₁) (hg : ∀ i, g i ∈ w271546 p dep K 1 c₂)
    (w512847 : ∀ q : ι' → v129527 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → v129527 K dep, (∀ i, z i ∈ w271546 p dep K 1 c₁) → (∀ i ∈ S, z i ∈ (V i ⊔ N) * w271546 p dep K 1 c) →
      (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈ (Z ⊔ N) * w271546 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    refine w375598 (by simpa using hA) (Submodule.mem_sup_left (w512847 z fun i => hz i ?_))
    exact Finset.notMem_empty i
  | insert j S hj ih =>
    intro z hz₁ w055033 hzV
    have hφ : ∏ i, g i * Function.update z j 1 i ∈ w271546 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := w923681 Finset.univ (fun i => g i * Function.update z j 1 i) (fun _ => c₂ + c₁) fun i _ => by
        refine w294710 (hg i) ?_
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact w860551 hc₁
        · rw [Function.update_of_ne hij]
          exact hz₁ i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rwa [add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have key : z j * ∏ i, g i * Function.update z j 1 i ∈
        (Z ⊔ N) * w271546 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)) := by
      refine Submodule.mul_induction_on (C := fun y => y * ∏ i, g i * Function.update z j 1 i ∈
          (Z ⊔ N) * w271546 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
        (w055033 j (Finset.mem_insert_self j S)) (fun v w573381 b hb => ?_) (fun x y hx hy => ?_)
      · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 w573381
        have e : (v₁ + n₁) * b * ∏ i, g i * Function.update z j 1 i =
            (v₁ * ∏ i, g i * Function.update z j 1 i) * b + (n₁ * ∏ i, g i * Function.update z j 1 i) * b := by
          ring
        rw [e]
        refine add_mem ?_ ?_
        · have h1 : v₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * w271546 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
            rw [← w077582]
            refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hV i hv₁
              · rw [Function.update_of_ne hij]
                exact hz₁ i
            · have hij : i ≠ j := fun h => hj (h ▸ hi)
              rw [Function.update_of_ne hij]
              exact w055033 i (Finset.mem_insert_of_mem hi)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hv₁
              · rw [Function.update_of_ne hij]
                exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
          refine w500730 le_rfl ?_ (w413573 h1 hb)
          rw [hcard]
          linarith
        · have h2 : n₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * w271546 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
            w500730 le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
          refine w500730 le_rfl ?_ (w413573 h2 hb)
          rw [hcard]
          linarith
      · rw [add_mul]
        exact add_mem hx hy
    have e : ∏ i, g i * z i = z j * ∏ i, g i * Function.update z j 1 i := by
      rw [← w077582, Function.update_eq_self]
    rw [e]
    exact key

theorem w397001 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (v129527 K dep))
    (N Z : Submodule K (v129527 K dep)) (g z : ι' → v129527 K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ w271546 p dep K 1 c₁) (hg : ∀ i, g i ∈ w271546 p dep K 1 c₂)
    (w512847 : ∀ q : ι' → v129527 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * w271546 p dep K 1 c) (hz₁ : ∀ i, z i ∈ w271546 p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * w271546 p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := w991433 V N Z g hc hc₁ hc₂ hV hg w512847 Finset.univ z hz₁ (fun i _ => hz i)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  refine w500730 le_rfl (le_of_eq ?_) h
  ring
end w993968


end w388873

open w388873 in
theorem w153349 : w641767 := by
  intro w564485 w546284 d N n k a a' κ E hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _
    den num e u mon τ γ' t γ G hden hτ w225853 w528902 => ?_⟩
  have hc : ((d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 : ℕ) : ℝ) ≤ k' :=
    Nat.cast_le.2 hk'
  push_cast at hc
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w076856 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have w530810 : (0 : ℝ) ≤ E * N := by positivity
  have w991471 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
  have w704178 : (0 : ℝ) ≤ a' * κ := by positivity
  have hbound : ∀ x : ℝ, x ≤ 2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ →
      (d : ℝ) * x ≤ d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_left hx w579870]
  have w578897 : 1 ≤ k' := le_trans (Nat.le_add_left 1 _) hk'
  have w058584 : k ≤ k' := le_trans (by omega) hk'
  have hb := w546284 p K α β σ μ (m + 1) d k' a E den num e u mon (Nat.succ_pos m) w578897
  have pf := fun i : Fin d => (w564485 p K (m + 1)).2.2.2.1 (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))
    fun x y hxy => Sum.inl_injective (Prod.ext_iff.1 hxy).1
  choose 𝒳 w123109 w041117 w404090 h w767044 hhom w470766 using w225853
  have w877471 : ∀ i : Fin d, ∀ x ∈ w783971 p K (m + 1) k (rel p K (m + 1) (den i) (num i)) * w271546 p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i)) x ∈
        w783971 p K (m + 1) k' (w101140 p K (m + 1) den num e u a E mon) * w271546 p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul] at h1
    have hdl : (w271546 p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))).toLinearMap ≤ w271546 p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul ((hb i).2.2.2 k w058584 ha) (hdl hb')) h1
  have w390249 : ∀ i : Fin d, ∀ x ∈ (𝒳 i ⊔ w783971 p K (m + 1) k (rel p K (m + 1) (den i) (num i))) * w271546 p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i)) x ∈
        ((𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))).toLinearMap ⊔
          w783971 p K (m + 1) k' (w101140 p K (m + 1) den num e u a E mon)) * w271546 p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul, Submodule.map_sup] at h1
    have hdl : (w271546 p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))).toLinearMap ≤ w271546 p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul (sup_le_sup le_rfl ((hb i).2.2.2 k w058584) ha) (hdl hb')) h1
  have w253723 : ∀ i : Fin d, w991323 (β := β) (μ := μ) p K (m + 1) den i =
      w199037 p _ K (rename (fun l => ((.inl (.inl l) : v409706 α β μ), i)) (map (w280455 K m) (den i))) := by
    intro i
    rw [← w244309, w991323, Nat.add_sub_cancel]
    rfl
  have w904985 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))
      (w445050 p K (m + 1) (β := β) (den i)) = w991323 (β := β) (μ := μ) p K (m + 1) den i := by
    intro i
    rw [w372345, (pf i).2.2.2.1, rename_rename, w253723]
    rfl
  have w282728 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))
      (w397321 p K (m + 1) (β := β) u) = w199037 p _ K (X ((.inl (.inl u) : v409706 α β μ), i)) := by
    intro i
    rw [w264736, (pf i).2.2.2.1, rename_X]
  have w913258 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))
      (w199037 p _ K (rename (fun s => Sum.inl (e s)) (h i))) = w881378 (β := β) (μ := μ) p K (m + 1) e (h i) i := by
    intro i
    rw [(pf i).2.2.2.1, rename_rename]
    rfl
  have w429662 : ∀ l : v409706 α β μ × Fin d, w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K (X l) ∈
      w271546 p _ K 1 1 := fun l => w786542 m 1 l zero_le_one
  have hδ : ∀ i : Fin d, w991323 (β := β) (μ := μ) p K (m + 1) den i ∈ w271546 p _ K 1 N := by
    intro i
    rw [w253723]
    refine w896042 ?_ (w094907 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((w889084 _ _).trans (hden i))
  have hf : ∀ i : Fin d, w881378 (β := β) (μ := μ) p K (m + 1) e (h i) i ∈ w271546 p _ K 1 κ := by
    intro i
    refine w896042 ?_ (w094907 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((hhom i).totalDegree_le)
  have hcong : ∀ (i : Fin d), ∀ q ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))).toLinearMap,
      w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q ∈
        (Submodule.span K {w516845 (β := β) (μ := μ) p K (m + 1) 2 i} ⊔
          w783971 p K (m + 1) k' (w101140 p K (m + 1) den num e u a E mon)) *
          w271546 p _ K 1 (2 * E * (N + 1) + a + E + k : ℝ) := by
    intro i q hq
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hq
    obtain ⟨B, hB, w290141⟩ := w404090 i Q hQ
    have w302449 := w877471 i _ w290141
    rw [map_mul, map_pow, map_sub, map_mul, map_pow, w904985, w282728] at w302449
    have hq' := (pf i).1 1 k Q (w123109 i hQ)
    have hB' := (pf i).1 1 k B hB
    have hg : w516845 (β := β) (μ := μ) p K (m + 1) 1 i ∈ w271546 p _ K 1 (N + 1 : ℝ) :=
      w896042 (by linarith) (w429662 _)
    have w761285 : w516845 (β := β) (μ := μ) p K (m + 1) 0 i * w991323 (β := β) (μ := μ) p K (m + 1) den i ∈
        w271546 p _ K 1 (N + 1 : ℝ) := w896042 (le_of_eq (by ring)) (w294710 (w429662 _) (hδ i))
    have h1 := w615887 (by linarith) hg w761285 (hb i).1 E
    have hU := (hb i).2.1
    have e1 : w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E *
          pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i)) Q =
        w516845 (β := β) (μ := μ) p K (m + 1) 2 i *
            pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i)) B +
          ((w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
              (w516845 (β := β) (μ := μ) p K (m + 1) 0 i * w991323 (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i)) Q +
            w991323 (β := β) (μ := μ) p K (m + 1) den i ^ E *
                (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i)) Q -
                  w199037 p _ K (X ((.inl (.inl u) : v409706 α β μ), i)) ^ a *
                    pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i)) B) *
              w516845 (β := β) (μ := μ) p K (m + 1) 0 i ^ E +
            -(w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
                (w516845 (β := β) (μ := μ) p K (m + 1) 0 i * w991323 (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              (w199037 p _ K (X ((.inl (.inl u) : v409706 α β μ), i)) ^ a *
                pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i)) B) +
            -(w516845 (β := β) (μ := μ) p K (m + 1) 2 i -
                w199037 p _ K (X ((.inl (.inl u) : v409706 α β μ), i)) ^ a *
                  w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i)) B) := by
      ring
    rw [AlgHom.toLinearMap_apply, e1]
    refine add_mem (w500730 le_sup_left (by linarith)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hB')) (w500730 le_sup_right le_rfl ?_)
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact w500730 le_rfl (by linarith) (w413573 h1 hq')
    · exact w500730 le_rfl (by linarith) (w413573 w302449 (w539713 (w429662 _) E))
    · exact w500730 le_rfl (by linarith)
        (w413573 (neg_mem h1) (w294710 (w539713 (w429662 _) a) hB'))
    · exact w500730 le_rfl (by linarith)
        (w413573 (w375598 le_rfl (neg_mem hU)) hB')
  have w512847 : ∀ q : Fin d → w007973 K (m + 1) (v409706 α β μ × Fin d), (∀ i, q i ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))).toLinearMap) →
      ∏ i, w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        w767405 p K (m + 1) k' den num e u a E mon τ γ G 1 := by
    intro q hq
    have w912812 : ∀ i, q i ∈ w271546 p _ K 1 k := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 1 k Q (w123109 i hQ)
    have w556389 : ∀ i, q i ∈ w271546 p _ K (fun l : v409706 α β μ × Fin d => τ l.1) γ' := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 _ γ' Q (w041117 i hQ)
    have h1 : ∏ i, w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈ w271546 p _ K 1 k' := by
      have := w923681 Finset.univ (fun i => w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * 1 + k : ℝ)) fun i _ => w294710 (w539713 (w429662 _) E) (w912812 i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact w896042 (by linarith [hbound (E * 1 + k) (by linarith)]) this
    have h2 : ∏ i, w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        w271546 p _ K (fun l : v409706 α β μ × Fin d => τ l.1) (γ 0) := by
      have := w923681 Finset.univ (fun i => w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * τ (.inr (.inl 1)) + γ' : ℝ)) fun i _ => w294710 (w539713 (w786542 m
          (fun l : v409706 α β μ × Fin d => τ l.1) ((.inr (.inl 1) : v409706 α β μ), i) (hτ _).1) E) (w556389 i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      refine w896042 ?_ this
      linarith [w528902, show (d : ℝ) * (E * τ (.inr (.inl 1)) + γ') = d * (γ' + E * τ (.inr (.inl 1))) by ring]
    have hZ' : ∀ q' : Fin d → w007973 K (m + 1) (v409706 α β μ × Fin d),
        (∀ i, q' i ∈ Submodule.span K {w516845 (β := β) (μ := μ) p K (m + 1) 2 i}) →
        ∏ i, (fun _ => (1 : w007973 K (m + 1) (v409706 α β μ × Fin d))) i * q' i ∈
          Submodule.span K {∏ i, w516845 (β := β) (μ := μ) p K (m + 1) 2 i} := by
      intro q' hq'
      choose c hc' using fun i => Submodule.mem_span_singleton.1 (hq' i)
      refine Submodule.mem_span_singleton.2 ⟨∏ i, c i, ?_⟩
      simp only [one_mul, ← hc', smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
    have h3 := w397001 (fun i => Submodule.span K {w516845 (β := β) (μ := μ) p K (m + 1) 2 i})
      (w783971 p K (m + 1) k' (w101140 p K (m + 1) den num e u a E mon))
      (Submodule.span K {∏ i, w516845 (β := β) (μ := μ) p K (m + 1) 2 i}) (fun _ => 1)
      (fun i => w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
      (c := 2 * E * (N + 1) + a + E + k) (c₁ := E + k + 1) (c₂ := 0) (by linarith) (by linarith) le_rfl
      (fun i => (Submodule.span_singleton_le_iff_mem _ _).2 (w896042 (by linarith) (w429662 _)))
      (fun _ => w860551 le_rfl) hZ' (fun i => hcong i (q i) (hq i))
      (fun i => w896042 (by linarith) (w294710 (w539713 (w429662 _) E) (w912812 i)))
    simp only [one_mul, Fintype.card_fin] at h3
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
      (Submodule.mem_iInf _).2 fun _ => ?_⟩)
    simp only [v485645, ite_true, pow_one]
    exact w500730 le_sup_left
      (by linarith [hbound (2 * E * (N + 1) + a + E + k + (E + k + 1) + 0) (by linarith)]) h3
  have w294828 := w397001
    (fun i => (𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))).toLinearMap)
    (w783971 p K (m + 1) k' (w101140 p K (m + 1) den num e u a E mon))
    (w767405 p K (m + 1) k' den num e u a E mon τ γ G 1)
    (fun i => w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E)
    (fun i => w991323 (β := β) (μ := μ) p K (m + 1) den i ^ E *
      w881378 (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a')
    (c := k) (c₁ := E * N + a' * κ + k) (c₂ := E) w532320 (by positivity) w076856
    (fun i => by
      rintro _ ⟨Q, hQ, rfl⟩
      exact w896042 (by linarith) ((pf i).1 1 k Q (w123109 i hQ)))
    (fun i => w896042 (le_of_eq (mul_one _)) (w539713 (w429662 _) E)) w512847
    (fun i => by
      have := w390249 i _ (w470766 i)
      rwa [map_mul, map_pow, map_pow, w904985, w913258] at this)
    (fun i => w896042 (by linarith) (w294710 (w539713 (hδ i) E) (w539713 (hf i) a')))
  refine ⟨h, fun i => ⟨w767044 i, hhom i⟩, ?_⟩
  have heq : w076424 (β := β) (μ := μ) p K (m + 1) den E *
      ∏ i, w881378 (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' =
      ∏ i, w516845 (β := β) (μ := μ) p K (m + 1) 1 i ^ E * (w991323 (β := β) (μ := μ) p K (m + 1) den i ^ E *
        w881378 (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a') := by
    rw [w076424, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [heq]
  rw [Fintype.card_fin] at w294828
  refine w500730 le_rfl ?_ w294828
  push_cast
  linarith [hbound (k + (E * N + a' * κ + k) + E) (by linarith)]

end w439130.v262029.w487073.w740849
