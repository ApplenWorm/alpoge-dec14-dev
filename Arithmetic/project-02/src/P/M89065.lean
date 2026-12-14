import P.M18070
import P.M14823
import P.M37218

namespace w630365

namespace w493976

open MvPolynomial w387988.w430892 w743285

section w289150

variable {k : Type} [Field k] {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) k} {E : Type} [Field E]
  [Algebra k E]

private theorem w093363 (hρ : v178736 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {y : Fin (r + 1) → E} (hy : w947263 ρ S y) {u : E} (hu : u ≠ 0) :
    w947263 ρ S (u • y) := by
  refine ⟨hy.1.smul hρ hu, fun p hp => ?_⟩
  obtain ⟨m, hm⟩ := hS p hp
  rw [w465852 hm, hy.2 p hp, mul_zero]

private def w140899 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k))
    (E : Type) [Field E] [Algebra k E] (b : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {a | ∀ y : Fin (r + 1) → E, w947263 ρ S y → y b = 1 → aeval y a = 0}
  add_mem' {a c} ha hc y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha hc
    rw [map_add, ha y hy hyb, hc y hy hyb, add_zero]
  zero_mem' y _ _ := map_zero _
  smul_mem' c a ha y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha
    rw [smul_eq_mul, map_mul, ha y hy hyb, mul_zero]

private theorem w154251 {S : Set (MvPolynomial (Fin (r + 1)) k)} {b : Fin (r + 1)}
    {a : MvPolynomial (Fin (r + 1)) k} :
    a ∈ w140899 ρ S E b ↔ ∀ y : Fin (r + 1) → E, w947263 ρ S y → y b = 1 → aeval y a = 0 :=
  Iff.rfl

private theorem w439032 (hρ : v178736 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {b : Fin (r + 1)} {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (w569101 : q ∈ w140899 ρ S E b) {y : Fin (r + 1) → E} (hy : w947263 ρ S y) :
    aeval y (X b * q) = 0 := by
  rw [map_mul, aeval_X]
  by_cases hyb : y b = 0
  · rw [hyb, zero_mul]
  · have h := w154251.1 w569101 _ (w093363 hρ hS hy (inv_ne_zero hyb)) (by simp [hyb])
    rw [w465852 hq] at h
    rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (inv_ne_zero hyb)), mul_zero]

private theorem w587095 (hρ : v178736 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : w122875 ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, w947263 ρ S y ∧ y b = 1) : (w140899 ρ S E b).IsPrime := by
  have w755456 : ¬ ∀ y : Fin (r + 1) → E, w947263 ρ S y → aeval y (X b : MvPolynomial (Fin (r + 1)) k) = 0 := by
    obtain ⟨y, hy, hyb⟩ := hb
    exact fun h => by simpa [hyb] using h y hy
  refine ⟨fun h => ?_, fun {a c} hac => ?_⟩
  · obtain ⟨y, hy, hyb⟩ := hb
    have := w154251.1 ((Ideal.eq_top_iff_one _).1 h) y hy hyb
    simp at this
  · obtain ⟨A, hA, hAa⟩ := w810767 a b a.totalDegree le_rfl
    obtain ⟨C, hC, w190810⟩ := w810767 c b c.totalDegree le_rfl
    have hAC : A * C ∈ w140899 ρ S E b := w154251.2 fun y hy hyb => by
      rw [map_mul, hAa E y hyb, w190810 E y hyb, ← map_mul]
      exact w154251.1 hac y hy hyb
    have h1 := hirr.2 (X b) (A * C) 1 _ (isHomogeneous_X k b) (hA.mul hC)
      fun y hy => w439032 hρ hS (hA.mul hC) hAC hy
    refine (hirr.2 A C _ _ hA hC (h1.resolve_left w755456)).imp (fun h => ?_) (fun h => ?_)
    · exact w154251.2 fun y hy hyb => by rw [← hAa E y hyb]; exact h y hy
    · exact w154251.2 fun y hy hyb => by rw [← w190810 E y hyb]; exact h y hy

private theorem w709168 (hρ : v178736 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : w122875 ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, w947263 ρ S y ∧ y b = 1) {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (w569101 : ¬ ∀ y : Fin (r + 1) → E, w947263 ρ S y → aeval y q = 0) :
    q ∉ w140899 ρ S E b := fun h => by
  rcases hirr.2 (X b) q 1 m (isHomogeneous_X k b) hq fun y hy => w439032 hρ hS hq h hy with h' | h'
  · obtain ⟨y, hy, hyb⟩ := hb
    simpa [hyb] using h' y hy
  · exact w569101 h'

private theorem w011990 [IsAlgClosed E] {S : Set (MvPolynomial (Fin (r + 1)) k)}
    {L : Type} [Field L] [Algebra k L] {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hxb : x b = 1)
    (w987718 : ∀ i, aeval x (ρ i) = 0) (hxS : ∀ p ∈ S, aeval x p = 0) {a : MvPolynomial (Fin (r + 1)) k}
    (ha : a ∈ w140899 ρ S E b) : aeval x a = 0 := by
  refine w672966 (E := E) (S ∪ Set.range ρ ∪ {X b - 1}) x ?_ a fun y hy => ?_
  · rintro s ((hs | ⟨i, rfl⟩) | hs)
    · exact hxS s hs
    · exact w987718 i
    · rw [Set.mem_singleton_iff.1 hs]
      simp [hxb]
  · have hyb : y b = 1 := by
      have h := hy (X b - 1) (by simp)
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    refine w154251.1 ha y ⟨⟨fun h => ?_, fun i => hy _ (by simp)⟩, fun p hp => hy p (by simp [hp])⟩ hyb
    have := congrFun h b
    simp [hyb] at this

private theorem w015234 {N : ℕ} {P₀ P : Ideal (MvPolynomial (Fin N) k)} [P₀.IsPrime] [P.IsPrime]
    (h : P₀ < P) :
    Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P) < Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P₀) := by
  by_contra hle
  push_neg at hle
  haveI : Algebra.FiniteType k (MvPolynomial (Fin N) k ⧸ P₀) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P₀) (Ideal.Quotient.mkₐ_surjective k P₀)
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := k) (S := MvPolynomial (Fin N) k ⧸ P₀))
  exact h.ne (w316152.v208295.w582335 h.le (by rw [← hd]; exact hle) hd.le)

open IntermediateField.algebraAdjoinAdjoin in
private theorem w169022 {L : Type} [Field L] [Algebra k L] (s : Set L) :
    Algebra.trdeg k (IntermediateField.adjoin k s) = Algebra.trdeg k (Algebra.adjoin k s) := by
  haveI : FaithfulSMul k (Algebra.adjoin k s) :=
    (faithfulSMul_iff_algebraMap_injective k _).2 (algebraMap k _).injective
  rw [← trdeg_add_eq k (Algebra.adjoin k s) (A := IntermediateField.adjoin k s),
    trdeg_eq_zero (R := Algebra.adjoin k s) (A := IntermediateField.adjoin k s), add_zero]

private theorem v461464 {a b : Cardinal} (h : a < b) : a + 1 ≤ b :=
  (Cardinal.add_one_le_succ a).trans (Order.succ_le_of_lt h)

end w289150

variable {k E : Type} [Field k] [Field E] [IsAlgClosed E] [Algebra k E] {r n n' : ℕ}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) k}

theorem w083411 (hρ : v178736 ρ) (hirr : w122875 ρ ∅ E) {K : Type} [Field K] [Algebra k K]
    {ξ : Fin (r + 1) → K}
    (w117854 : ∀ i, aeval ξ (ρ i) = 0)
    (hξ : ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
      (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, v915932 ρ y → y b = 1 → aeval y a = 0))
    (w219096 : ∀ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → E, v915932 ρ y → aeval y q = 0))
    (σ : Fin n' → MvPolynomial (Fin (r + 1)) k) (hσ : v178736 σ)
    (hW : ∀ S : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S, ∃ m, p.IsHomogeneous m) → w122875 ρ S E →
      (∀ y : Fin (r + 1) → E, w947263 ρ S y → ∀ i, aeval y (σ i) = 0) →
      ∃ S' : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ w122875 ρ S' E ∧
        (∀ y : Fin (r + 1) → E, w947263 ρ S y → w947263 ρ S' y) ∧
        (∃ y : Fin (r + 1) → E, w947263 ρ S' y ∧ ¬ w947263 ρ S y) ∧
        ∃ y : Fin (r + 1) → E, v915932 ρ y ∧ ¬ w947263 ρ S' y)
    (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L) (hxb : x b = 1)
    (w987718 : ∀ i, aeval x (ρ i) = 0) (w689345 : ∀ i, aeval x (σ i) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Algebra.trdeg k K := by
  classical
  set w715144 : Set (MvPolynomial (Fin (r + 1)) k) := {p | (∃ m, p.IsHomogeneous m) ∧ aeval x p = 0}
  have w728655 : ∀ p ∈ w715144, ∃ m, p.IsHomogeneous m := fun p hp => hp.1
  have w250639 : ∀ p ∈ w715144, aeval x p = 0 := fun p hp => hp.2
  have w307406 : ∀ q : MvPolynomial (Fin (r + 1)) k, (∀ y : Fin (r + 1) → E, w947263 ρ w715144 y → aeval y q = 0) →
      aeval x q = 0 := fun q hq =>
    w011990 (E := E) (b := b) hxb w987718 w250639 (w154251.2 fun y hy _ => hq y hy)
  have hy0 : ∃ y : Fin (r + 1) → E, w947263 ρ w715144 y ∧ y b = 1 := by
    by_contra h
    push_neg at h
    have := w011990 (E := E) (ρ := ρ) (S := w715144) (a := 1) hxb w987718 w250639
      (w154251.2 fun y hy hyb => absurd hyb (h y hy))
    simp at this
  have w692862 : w122875 ρ w715144 E := by
    obtain ⟨y, hy, -⟩ := hy0
    refine ⟨⟨y, hy⟩, fun p q a c hp hq hpq => ?_⟩
    have hx := w307406 _ hpq
    rw [map_mul] at hx
    rcases mul_eq_zero.1 hx with h | h
    · exact Or.inl fun y hy => hy.2 p ⟨⟨a, hp⟩, h⟩
    · exact Or.inr fun y hy => hy.2 q ⟨⟨c, hq⟩, h⟩
  obtain ⟨S', w081977, w465769, hsub, ⟨w223984, hy1, w890551⟩, ⟨y2, hy2, w574872⟩⟩ :=
    hW w715144 w728655 w692862 fun y hy i => hy.2 _ ⟨hσ i, w689345 i⟩
  obtain ⟨w253539, w141248, w970697⟩ := hy0
  have hb' : ∃ y : Fin (r + 1) → E, w947263 ρ S' y ∧ y b = 1 := ⟨w253539, hsub w253539 w141248, w970697⟩
  have w055743 : ∃ y : Fin (r + 1) → E, w947263 ρ ∅ y ∧ y b = 1 := ⟨w253539, ⟨w141248.1, by simp⟩, w970697⟩
  have w051468 : ∀ p ∈ S', aeval x p = 0 := fun p hp => w307406 p fun y hy => (hsub y hy).2 p hp
  haveI := w587095 hρ (S := ∅) (by simp) hirr w055743
  haveI := w587095 hρ w081977 w465769 hb'
  let f : MvPolynomial (Fin (r + 1)) k →ₐ[k] Algebra.adjoin k (Set.range x) :=
    (aeval x).codRestrict _ fun p => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨s, hs⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hs
    obtain ⟨p, rfl⟩ := hs
    exact ⟨p, rfl⟩
  have w053256 : ∀ a, a ∈ RingHom.ker f ↔ aeval x a = 0 := fun a => by
    rw [RingHom.mem_ker, ← Subalgebra.coe_eq_zero]
    rfl
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have h0 : w140899 ρ ∅ E b < w140899 ρ S' E b := by
    refine lt_of_le_of_ne (fun a ha => w154251.2 fun y hy hyb => w154251.1 ha y ⟨hy.1, by simp⟩ hyb)
      fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ S', aeval y2 p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact w574872 ⟨hy2, hc⟩
    obtain ⟨m, hm⟩ := w081977 p hp
    refine w709168 hρ (S := ∅) (by simp) hirr w055743 hm (fun w573381 => hpy (w573381 y2 ⟨hy2, by simp⟩)) ?_
    rw [h]
    exact w154251.2 fun y hy _ => hy.2 p hp
  have h1 : w140899 ρ S' E b < RingHom.ker f := by
    refine lt_of_le_of_ne (fun a ha => (w053256 a).2 (w011990 hxb w987718 w051468 ha)) fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ w715144, aeval w223984 p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact w890551 ⟨hy1.1, hc⟩
    obtain ⟨m, hm⟩ := hp.1
    refine w709168 hρ w081977 w465769 hb' hm (fun w573381 => hpy (w573381 w223984 hy1)) ?_
    rw [h, w053256]
    exact hp.2
  have w529691 : ξ b ≠ 0 := by
    intro h
    have := (w219096 (X b) 1 (isHomogeneous_X k b)).1 (by simp [h]) w253539 w141248.1
    simp [w970697] at this
  have w441061 : ∀ a, a ∈ w140899 ρ ∅ E b ↔ aeval (fun l => ξ l / ξ b) a = 0 := fun a => by
    rw [w154251, hξ b w529691]
    exact ⟨fun h y hy hyb => h y ⟨hy, by simp⟩ hyb, fun h y hy hyb => h y hy.1 hyb⟩
  have hK : Algebra.trdeg k (MvPolynomial (Fin (r + 1)) k ⧸ w140899 ρ ∅ E b) ≤ Algebra.trdeg k K := by
    refine trdeg_le_of_injective (Ideal.Quotient.liftₐ _ (aeval fun l => ξ l / ξ b)
      fun a ha => (w441061 a).1 ha) ?_
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, w441061]
    exact hq
  rw [w169022, ← (Ideal.quotientKerAlgEquivOfSurjective hf).trdeg_eq, ← one_add_one_eq_two, ← add_assoc]
  exact (add_le_add (v461464 (w015234 h1)) le_rfl).trans
    ((v461464 (w015234 h0)).trans hK)

end w493976

end w630365
