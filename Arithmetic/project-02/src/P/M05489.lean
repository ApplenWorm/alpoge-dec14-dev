import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w164831

open w439130.V.w052580

section

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem w082483 (p : ℕ) (a : K) (w : Fin p → K) :
    w172914 L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      exteriorPower.ιMulti K (p + 1)
        (Fin.cons (KaehlerDifferential.D L K a) fun i => KaehlerDifferential.D L K (w i)) := by
  unfold w172914
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem w652963 (p : ℕ) (a : K) (w : Fin p → K) (h : KaehlerDifferential.D L K a = 0) :
    w172914 L (p + 1) (Fin.cons a w : Fin (p + 1) → K) = 0 := by
  rw [w082483]
  exact AlternatingMap.map_coord_zero _ 0 (by simpa using h)

theorem w552530 (p : ℕ) (a b e u v : K) (w : Fin p → K)
    (h : KaehlerDifferential.D L K a =
      u • KaehlerDifferential.D L K b + v • KaehlerDifferential.D L K e) :
    w172914 L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      u • w172914 L (p + 1) (Fin.cons b w : Fin (p + 1) → K) +
        v • w172914 L (p + 1) (Fin.cons e w : Fin (p + 1) → K) := by
  rw [w082483, w082483, w082483, h]
  have e1 := fun x y =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_add
      (fun i => KaehlerDifferential.D L K (w i)) x y
  have e2 := fun (c : K) x =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_smul
      (fun i => KaehlerDifferential.D L K (w i)) c x
  simp only [AlternatingMap.coe_multilinearMap] at e1 e2
  rw [e1, e2, e2]

theorem w997906 [CharZero L] {s : K} (hs : IsAlgebraic L s) :
    KaehlerDifferential.D L K s = 0 := by
  have hi := hs.isIntegral
  have hsep := (minpoly.irreducible hi).separable
  have h0 := (KaehlerDifferential.D L K).map_aeval (minpoly L s) s
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval L s))

theorem w816136 {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : KaehlerDifferential.D L K s = 0) :
    v489398 L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  unfold v489398
  exact Finset.sum_eq_zero fun a _ => by rw [w652963 p s (y a) h, smul_zero]

theorem w097526 {p t : ℕ} (u : K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    v489398 L (fun a => u * c a) y = u • v489398 L c y := by
  simp [v489398, Finset.smul_sum, mul_smul]

end

theorem v776837 {K : Type} [Field K] (O : ValuationSubring K) (x : K) (m : ℕ)
    (h : x ^ (m + 1) ∈ O) : x ∈ O := by
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have e : x = x ^ (m + 1) * x⁻¹ ^ m := by
    rw [pow_succ, inv_pow]; field_simp
  rw [e] at hx
  exact hx (O.mul_mem _ _ h (O.pow_mem hinv _))

end w164831

namespace w164831

open w439130.V.w052580

theorem v478784 {w763331 K K' : Type} [Field w763331] [CharZero w763331] [Field K] [Algebra w763331 K] [Field K']
    [Algebra w763331 K'] [Algebra K K'] [IsScalarTower w763331 K K'] [Algebra.IsAlgebraic K K']
    (trdeg : w824050) (w130779 : w521420) (dual : Dual) (extend : v651840)
    (hX : Nonempty (v827334 w763331 K)) {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : v489398 w763331 (fun a => algebraMap K K' (c a))
      (fun a => (Fin.cons (algebraMap K K' s) (fun i => algebraMap K K' (y a i)) :
        Fin (p + 1) → K')) = 0) :
    v489398 w763331 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨n, z, hz⟩ := trdeg w763331 K hX
  obtain ⟨D, hD⟩ := (dual w763331 K n z).1 hz
  have hz' : IsTranscendenceBasis w763331 (algebraMap K K' ∘ z) := hz.algebraMap_comp
  obtain ⟨D', hD'⟩ := (dual w763331 K' n _).1 hz'
  have w855606 : ∀ j w, D' j (algebraMap K K' w) = algebraMap K K' (D j w) := by
    intro j w
    rw [extend w763331 K w763331 K' (algebraMap K K') n D z (D' j) w
      (fun a => ⟨a, IsScalarTower.algebraMap_apply w763331 K K' a⟩) hD]
    rw [Finset.sum_eq_single j]
    · have := hD'.1 j j
      simp only [Function.comp_apply, ↓reduceIte] at this
      rw [this, mul_one]
    · intro i _ hij
      have := hD'.1 j i
      simp only [Function.comp_apply, Ne.symm hij, ↓reduceIte] at this
      rw [this, mul_zero]
    · simp
  have w346771 : ∀ {q : ℕ} (J : Fin q → Fin n) (v : Fin q → K),
      algebraMap K K' (v015178 (D ∘ J) v) = v015178 (D' ∘ J) (algebraMap K K' ∘ v) := by
    intro q J v
    unfold v015178
    rw [RingHom.map_det]
    congr 1
    ext a i
    simp [w855606]
  have h0 : v489398 w763331 (Fin.elim0 : Fin 0 → K') (Fin.elim0 : Fin 0 → Fin (p + 1) → K') = 0 := by
    simp [v489398]
  have hK' := ((w130779 w763331 K' (p + 1)).2 t 0 _ _ Fin.elim0 Fin.elim0).1 (h.trans h0.symm)
  have key := ((w130779 w763331 K (p + 1)).2 t 0 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K))
    Fin.elim0 Fin.elim0).2 n D z hD (by
      intro J _
      apply (algebraMap K K').injective
      have := hK' (D' ∘ J)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero] at this ⊢
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, w346771, Fin.comp_cons]
      rfl)
  rw [key]
  simp [v489398]

theorem w379752 {w763331 K K' : Type} [Field w763331] [Field K] [Algebra w763331 K] [Field K']
    [Algebra w763331 K'] [Algebra K K'] [IsScalarTower w763331 K K'] (root : v375591) (transport : v652689)
    {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (g : K) (u : K') (hg : g ≠ 0)
    (hu : u ^ (m + 1) = algebraMap K K' g)
    (w463900 : ∀ O : ValuationSubring K, (∀ a : w763331, algebraMap w763331 K a ∈ O) →
      w119994 O (v532100 (m + 1) (v489398 w763331 c y) g))
    (O' : ValuationSubring K') (w494166 : ∀ a : w763331, algebraMap w763331 K' a ∈ O') :
    w248041 O' (v489398 w763331 (fun a => u * algebraMap K K' (c a))
      (fun a i => algebraMap K K' (y a i))) := by
  set φ := algebraMap K K'
  have hO : ∀ a : w763331, algebraMap w763331 K a ∈ O'.comap φ := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact w494166 a
  obtain ⟨t1, c1, w223984, hc1, he⟩ := root w763331 K p m (O'.comap φ) (v489398 w763331 c y) g hg (w463900 _ hO)
  have ht := transport w763331 K w763331 K' φ p t t1 c y (fun a => c1 a / ∏ i, w223984 a i) w223984
    (fun a => ⟨a, IsScalarTower.algebraMap_apply w763331 K K' a⟩) he
  refine ⟨t1, fun a => u * φ (c1 a), fun a i => φ (w223984 a i), fun a => ?_, ?_⟩
  · apply v776837 _ _ m
    rw [mul_pow, hu, ← map_pow, ← map_mul]
    exact ValuationSubring.mem_comap.mp (hc1 a)
  · rw [w097526]
    change u • v489398 w763331 (φ ∘ c) (fun a => φ ∘ y a) = _
    rw [ht, ← w097526]
    congr 1
    funext a
    simp [map_div₀, map_prod, mul_div_assoc]

end w164831

namespace w164831

open w439130.V.w052580

theorem w225773 {w763331 K Ω : Type} [Field w763331] [Field K] [Algebra w763331 K] [Field Ω] [Algebra K Ω]
    [Algebra w763331 Ω] [IsScalarTower w763331 K Ω] (X : v827334 w763331 K) (w575353 w118748 : Ω) (hr : w575353 ≠ 0)
    (hσ : w118748 ≠ 0) : Nonempty (v827334 w763331 (IntermediateField.adjoin K ({w575353, w118748} : Set Ω))) := by
  set E := IntermediateField.adjoin K ({w575353, w118748} : Set Ω)
  let r : E := ⟨w575353, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨w118748, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let x : Fin (X.M + 2 + 1) → E := fun i =>
    if h : (i : ℕ) < X.M + 1 then algebraMap K E (X.x ⟨i, h⟩)
    else if (i : ℕ) = X.M + 1 then r else σ
  have hxK : ∀ b : Fin (X.M + 1), x ⟨b, by omega⟩ = algebraMap K E (X.x b) := fun b => by
    simp only [x, b.2, ↓reduceDIte]
  have hxr : x ⟨X.M + 1, by omega⟩ = r := by simp [x]
  have w689345 : x ⟨X.M + 2, by omega⟩ = σ := by simp [x]
  refine ⟨⟨X.M + 2, x, ?_, ?_, ?_⟩⟩
  · have := hxK 0
    simpa [X.x_zero] using this
  · intro i
    simp only [x]
    split_ifs
    · exact (map_ne_zero _).2 (X.x_ne _)
    · exact fun h => hr (congrArg Subtype.val h)
    · exact fun h => hσ (congrArg Subtype.val h)
  · set A := IntermediateField.adjoin w763331 (Set.range x)
    have hK : ∀ k : K, algebraMap K E k ∈ A := by
      intro k
      have hk : k ∈ IntermediateField.adjoin w763331 (Set.range X.x) :=
        X.w501751 ▸ IntermediateField.mem_top
      have := (IntermediateField.mem_map (f := IsScalarTower.toAlgHom w763331 K E) _).2 ⟨k, hk, rfl⟩
      rw [IntermediateField.adjoin_map] at this
      refine IntermediateField.adjoin.mono _ _ _ ?_ this
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, hxK b⟩
    let A' : IntermediateField K E := A.toSubfield.toIntermediateField hK
    have hle : IntermediateField.adjoin K ({w575353, w118748} : Set Ω) ≤ A'.map E.val := by
      rw [IntermediateField.adjoin_le_iff]
      have w207605 : r ∈ A := IntermediateField.subset_adjoin w763331 _ ⟨_, hxr⟩
      have w492202 : σ ∈ A := IntermediateField.subset_adjoin w763331 _ ⟨_, w689345⟩
      intro w hw
      rcases hw with rfl | rfl
      · exact (IntermediateField.mem_map _).2 ⟨r, w207605, rfl⟩
      · exact (IntermediateField.mem_map _).2 ⟨σ, w492202, rfl⟩
    rw [eq_top_iff]
    intro e _
    obtain ⟨e', w681963, hee⟩ := hle e.2
    have : e' = e := Subtype.ext hee
    exact this ▸ w681963

end w164831

namespace w164831

open w439130.V.w052580

section

variable {w763331 E : Type} [Field w763331] [Field E] [Algebra w763331 E]

theorem w823783 {p t : ℕ} (σ r : E) (hr : r ≠ 0) (c : Fin t → E) (w : Fin t → Fin p → E)
    (h1 : ∑ a, w172914 w763331 (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) = 0)
    (h2 : ∑ a, w172914 w763331 (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) = 0) :
    v489398 w763331 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, w172914 w763331 (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) =
      σ • w172914 w763331 (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) +
      (r * c a) • w172914 w763331 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => w552530 p _ _ _ _ _ _ (by rw [mul_assoc, Derivation.leibniz])
  simp only [e, Finset.sum_add_distrib, ← Finset.smul_sum, h1, smul_zero, zero_add] at h2
  have h4 : r • v489398 w763331 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
    rw [← w097526]
    exact h2
  exact (smul_eq_zero.mp h4).resolve_left hr

theorem w089017 {p t : ℕ} (m : ℕ) (σ s : E) (hσ : σ ^ (m + 1) = s) (c : Fin t → E)
    (w : Fin t → Fin p → E) (h : v489398 w763331 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0) :
    v489398 w763331 c (fun a => (Fin.cons s (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, w172914 w763331 (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E) =
      (((m + 1 : ℕ) : E) * σ ^ m) • w172914 w763331 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => by
      rw [w552530 p s σ σ (((m + 1 : ℕ) : E) * σ ^ m) 0 _ (by
        rw [← hσ, Derivation.leibniz_pow, zero_smul, add_zero, mul_smul, Nat.cast_smul_eq_nsmul]
        simp)]
      simp
  unfold v489398 at h ⊢
  calc ∑ a, c a • w172914 w763331 (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E)
      = ∑ a, (((m + 1 : ℕ) : E) * σ ^ m) •
          (c a • w172914 w763331 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E)) :=
        Finset.sum_congr rfl fun a _ => by rw [e, smul_smul, smul_smul, mul_comm]
    _ = 0 := by rw [← Finset.smul_sum, h, smul_zero]

end

end w164831

namespace w164831

open w439130.V.w052580

theorem v044035 {w763331 K : Type} [Field w763331] [Algebra w763331 ℂ] [CharZero w763331] [Field K] [Algebra w763331 K]
    (trdeg : w824050) (w130779 : w521420) (dual : Dual) (transport : v652689) (extend : v651840)
    (root : v375591) (w329719 : w754510) {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (f s : K) (hX : Nonempty (v827334 w763331 K)) (hf : f ≠ 0) (hs : s ≠ 0)
    (w463900 : ∀ O : ValuationSubring K, (∀ a : w763331, algebraMap w763331 K a ∈ O) →
      w119994 O (v532100 (m + 1) (v489398 w763331 c y) f) ∧
        w119994 O (v532100 (m + 1) (v489398 w763331 c y) (s * f))) :
    v489398 w763331 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨w575353, hr0⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) f) (Nat.succ_pos m)
  obtain ⟨w118748, w732630⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) s) (Nat.succ_pos m)
  have w236941 : w575353 ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at hr0
    exact hf hr0
  have w626891 : w118748 ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at w732630
    exact hs w732630
  set E := IntermediateField.adjoin K ({w575353, w118748} : Set (AlgebraicClosure K))
  have w121828 : Nonempty (v827334 w763331 E) := w225773 hX.some w575353 w118748 w236941 w626891
  have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_tower_bot
  let r : E := ⟨w575353, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨w118748, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have hr : r ^ (m + 1) = algebraMap K E f := Subtype.ext hr0
  have hσ : σ ^ (m + 1) = algebraMap K E s := Subtype.ext w732630
  have hr1 : r ≠ 0 := fun h => w236941 (congrArg Subtype.val h)
  set φ := algebraMap K E
  have h1 := w329719 w763331 E t p (fun a => r * φ (c a)) (fun a i => φ (y a i)) w121828
    (fun O' w494166 => w379752 root transport c y f r hf hr (fun O hO => (w463900 O hO).1) O' w494166)
  have h2 := w329719 w763331 E t p (fun a => (σ * r) * φ (c a)) (fun a i => φ (y a i)) w121828
    (fun O' w494166 => w379752 root transport c y (s * f) (σ * r) (mul_ne_zero hs hf)
      (by rw [mul_pow, hσ, hr, map_mul]) (fun O hO => (w463900 O hO).2) O' w494166)
  have h3 := w823783 σ r hr1 (fun a => φ (c a)) (fun a i => φ (y a i)) h1 h2
  apply v478784 (K' := E) trdeg w130779 dual extend hX c y s
  exact w089017 m σ (φ s) hσ _ _ h3

end w164831

theorem w164831 : w763101 := by
  intro trdeg w130779 dual transport extend root w523123 w329719 L K _ _ _ _ p m t c y f s
    hX hf w463900
  have : CharZero L := (algebraMap L ℂ).charZero
  by_cases hs : IsAlgebraic L s
  · exact w164831.w816136 c y s (w164831.w997906 hs)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    rcases m with _ | m
    · exfalso
      apply hs
      have h1 := w523123 L K p (v489398 L c y) f fun O hO => (w463900 O hO).1
      have h2 := w523123 L K p (v489398 L c y) (s * f) fun O hO => (w463900 O hO).2
      have := h2.mul h1.inv
      rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one] at this
    · exact ⟨m, rfl⟩
  have hs0 : s ≠ 0 := fun h => hs (h ▸ isAlgebraic_zero)
  exact w164831.v044035 trdeg w130779 dual transport extend root w329719 c y f s hX hf hs0
    w463900

end w439130.w691679
