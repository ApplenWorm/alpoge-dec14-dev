import P.M11232
import P.M19154
set_option autoImplicit false

namespace w675311.K.w979360
open Matrix IntermediateField Set w803620 w740347.w196953.J

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}

theorem w348245 (A : Subalgebra k E) (e : E) (eA : e ∈ A) (e0 : e ≠ 0) (T : Set E) (hT : ∀ t ∈ T, e * t ∈ A) (top : adjoin k T = ⊤) :
    IsFractionRing A E := by
  have h : ∀ x ∈ adjoin k T, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b := by
    intro x hx
    induction hx using adjoin_induction with
    | mem t ht => exact ⟨e * t, hT t ht, e, eA, e0, (mul_div_cancel_left₀ t e0).symm⟩
    | algebraMap c => exact ⟨_, A.algebraMap_mem c, 1, A.one_mem, one_ne_zero, (div_one _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, w277002, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', w334803, rfl⟩ := hy
      exact ⟨_, add_mem (mul_mem ha hb') (mul_mem hb ha'), _, mul_mem hb hb', mul_ne_zero w277002 w334803, div_add_div _ _ w277002 w334803⟩
    | inv x _ hx =>
      obtain ⟨a, ha, b, hb, w277002, rfl⟩ := hx
      by_cases a0 : a = 0
      · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [a0]⟩
      · exact ⟨b, hb, a, ha, a0, inv_div _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, w277002, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', w334803, rfl⟩ := hy
      exact ⟨_, mul_mem ha ha', _, mul_mem hb hb', mul_ne_zero w277002 w334803, div_mul_div_comm _ _ _ _⟩
  refine IsFractionRing.of_field A E fun x => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := h x (top ▸ mem_top)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

structure w151962 (A : Subalgebra k E) (𝓛 : Set (ValuationSubring E)) : Prop where
  w726233 : ∀ O ∈ 𝓛, w927134 k O ∧ ∀ a ∈ A, a ∈ O
  fin : ∀ f, {O ∈ 𝓛 | f ∉ O}.Finite
  keep : ∀ δ : Derivation k E E, (∀ a ∈ A, δ a ∈ A) → ∀ O ∈ 𝓛, ∀ a ∈ O, δ a ∈ O
  w870350 : ∀ q, (∀ O ∈ 𝓛, q ∈ O) → ∀ O : ValuationSubring E, (∀ a ∈ A, a ∈ O) → q ∈ O

theorem w151962.w070906 {A : Subalgebra k E} {𝓛 : Set (ValuationSubring E)} (h : w151962 A 𝓛) (fg : A.FG) (fr : IsFractionRing A E)
    (δ : Derivation k E E) : {O ∈ 𝓛 | ¬ w746031 δ O univ}.Finite := by
  obtain ⟨s, hs⟩ := fg
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) s fun x => δ x
  have c0 : ((c : A) : E) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero c.2 (Subtype.ext h0)
  have h1 : ∀ a ∈ A, (((c : A) : E) • δ) a ∈ A := by
    intro a ha
    have ha' : a ∈ Algebra.adjoin k (s : Set E) := hs.symm ▸ ha
    clear ha
    induction ha' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, hb⟩ := hc x hx
      have e : (((c : A) : E) • δ) x = (b : E) := hb.symm
      rw [e]; exact b.2
    | algebraMap r => rw [Derivation.map_algebraMap]; exact A.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y w382937 my hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (hs ▸ w382937) hy) (mul_mem (hs ▸ my) hx)
  refine (h.fin ((c : A) : E)⁻¹).subset fun O hO => ⟨hO.1, fun hi => hO.2 fun a _ ha => ?_⟩
  have h2 := mul_mem hi (h.keep _ h1 O hO.1 a ha)
  rwa [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c0] at h2

theorem w091098 (D : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (h : ∀ a b, D a (u b) ∈ O) :
    O.valuation (w707046 D u) ≤ 1 :=
  w597286 u fun _ => Finset.prod_le_one' fun _ _ => (O.valuation_le_one_iff _).2 (h _ _)

theorem w088351 (D : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (h : ∀ a b, D a (u b) ∈ O) (i : Fin n)
    (γ : O.ValueGroup) (hi : ∀ a, O.valuation (D a (u i)) ≤ γ) : O.valuation (w707046 D u) ≤ γ :=
  w597286 u fun τ => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => (O.valuation_le_one_iff _).2 (h _ _))).trans (hi _)

theorem v466447 [CharZero k] (O : ValuationSubring E) (hO : w927134 k O) (δ : Derivation k E E) (hδ : ∀ a ∈ O, δ a ∈ O) (e : E) (e0 : e ≠ 0)
    (e1 : O.valuation e < 1) (he : δ e / e ∈ O) (x : E) (hx : O.valuation x < 1) : O.valuation (δ x) < 1 := by
  have := hO.1
  have := w684624 k E
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  have w228463 : e ∈ O := (O.valuation_le_one_iff e).1 e1.le
  have w726451 : x ∈ O := (O.valuation_le_one_iff x).1 hx.le
  have p1 : O.valuation (p : E) < 1 := (O.valuation_lt_one_iff p).1 (by
    rw [hp.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self p)
  have p0 : (p : E) ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
  obtain ⟨a, ε, hε⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨e, w228463⟩ : O)) (fun h => e0 (congrArg Subtype.val h)) hp
  have h1 : e = ((ε : O) : E) * (p : E) ^ a := congrArg Subtype.val hε
  have h2 : ((ε : O) : E) * ((ε⁻¹ : Oˣ) : O) = 1 := congrArg Subtype.val ε.mul_inv
  have ε0 : ((ε : O) : E) ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h3 : ((ε : O) : E)⁻¹ ∈ O := by rw [inv_eq_of_mul_eq_one_right h2]; exact Subtype.prop _
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := by
    rcases a with _ | b
    · rw [h1, pow_zero, mul_one, O.valuation_unit] at e1
      exact absurd e1 (lt_irrefl _)
    · exact ⟨b, rfl⟩
  have w277002 : ((b : E) + 1) ≠ 0 := Nat.cast_add_one_ne_zero b
  have h4 : ((b : E) + 1)⁻¹ ∈ O := by simpa using hO.2 ((b : k) + 1)⁻¹
  have h5 : δ p = p * (((b : E) + 1)⁻¹ * (δ e / e - δ ((ε : O) : E) * ((ε : O) : E)⁻¹)) := by
    rw [h1, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have w911673 := mul_mem h4 (sub_mem he (mul_mem (hδ _ (ε : O).2) h3))
  generalize ((b : E) + 1)⁻¹ * (δ e / e - δ ((ε : O) : E) * ((ε : O) : E)⁻¹) = r at h5 w911673
  have h7 : (⟨x, w726451⟩ : O) ∈ Ideal.span {p} := hp.maximalIdeal_eq ▸ (O.valuation_lt_one_iff ⟨x, w726451⟩).2 hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h7
  have w376869 : x = (p : E) * c := congrArg Subtype.val hc
  have w004267 : δ x = p * (δ c + c * r) := by rw [w376869, Derivation.leibniz, h5, smul_eq_mul, smul_eq_mul]; ring
  rw [w004267, map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (add_mem (hδ _ c.2) (mul_mem c.2 w911673)))).trans_lt p1

variable [CharZero k] {z : Fin n → E} {D : Fin n → Derivation k E E}

theorem w102136 (F : w387038 z D) (D' : Fin n → Derivation k E E) (u : Fin n → E) : w707046 D' u = w707046 D' z * w707046 D u := by
  have := F.v709014
  exact w375084 F.dual (AlgHom.id k E) D' u

theorem v675756 (F : w387038 z D) (D' : Fin n → Derivation k E E) (O : ValuationSubring E) (h : ∀ b, ∀ a ∈ O, D' b a ∈ O) {M : ℕ} {g : E}
    (hg : w588642 D O M g 1) : g * w707046 D' z ^ M ∈ O := by
  obtain ⟨u, hu, h1⟩ := hg
  have h2 := w091098 D' O u fun a b => h a _ (hu b)
  rw [w102136 F, map_mul] at h2
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rw [one_mul] at h1
  refine (mul_le_mul' h1 le_rfl).trans ?_
  rw [← mul_pow, mul_comm]
  exact pow_le_one' h2 M

theorem w826084 (F : w387038 z D) (D' : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (π : E) (w837908 : π ≠ 0)
    (w553975 : O.valuation π ≤ 1) (h : O.valuation (w707046 D' u) ≤ O.valuation π) {M s : ℕ} (hs : s ≤ M) {g : E}
    (hg : O.valuation (g * π ^ s) ≤ O.valuation (w707046 D u) ^ M) : g * w707046 D' z ^ M ∈ O := by
  have p0 : 0 < O.valuation π ^ M := pow_pos (O.valuation.pos_iff.2 w837908) M
  rw [w102136 F, map_mul] at h
  rw [map_mul, map_pow] at hg
  rw [← O.valuation_le_one_iff, map_mul, map_pow, ← mul_le_mul_iff_left₀ p0, one_mul]
  calc O.valuation g * O.valuation (w707046 D' z) ^ M * O.valuation π ^ M
      = O.valuation (w707046 D' z) ^ M * (O.valuation g * O.valuation π ^ M) := by rw [mul_comm (O.valuation g), mul_assoc]
    _ ≤ O.valuation (w707046 D' z) ^ M * O.valuation (w707046 D u) ^ M :=
        mul_le_mul' le_rfl ((mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' w553975 hs)).trans hg)
    _ ≤ O.valuation π ^ M := by rw [← mul_pow]; exact pow_le_pow_left' h M

theorem v762676 (w824676 : w999701) (F : w387038 z D) {A : Subalgebra k E} {𝓛 : Set (ValuationSubring E)} (c : w151962 A 𝓛) (D' : Fin n → Derivation k E E)
    (hD : ∀ b, ∀ a ∈ A, D' b a ∈ A) (w579066 : w707046 D' z ≠ 0) (q : E)
    (hq : ∀ O ∈ 𝓛, ∀ (u : Fin n → E) i, w220459 k O u i → w369767 O (u i) → q ∈ O) (O : ValuationSubring E) (hO : ∀ a ∈ A, a ∈ O) : q ∈ O := by
  refine c.w870350 q (fun O' h' => ?_) O hO
  rcases w824676 k E F.fg (Fin n) z D F O' (c.w726233 O' h').1 with h | ⟨u, i, h1, h2⟩
  · have := v675756 F D' O' (fun b => c.keep _ (hD b) O' h') (h (q / w707046 D' z))
    rwa [pow_one, div_mul_cancel₀ _ w579066] at this
  · exact hq O' h' u i h1 h2

omit [CharZero k] in
theorem w880513 {O : ValuationSubring E} (h : ∀ a, w588642 D O 1 a 1) (M : ℕ) (g : E) : w588642 D O (M + 1) g 1 := by
  simpa using ((h 1).pow M).mul (h g)

theorem v044035 (o : w914356) (ex : ∀ A : Subalgebra k E, A.FG → IsFractionRing A E → ∃ 𝓛, w151962 A 𝓛) {q : ℕ} (y : Fin q → E)
    (μ : ValuationSubring E → ℕ) (F : w387038 z D) (w059429 : w133201 k y μ) : ∃ 𝒜, w731189 D μ 𝒜 := by
  obtain ⟨q₁, P, A, z₁, D₁, hA, w929975⟩ := o.w918740 k E (range y) (finite_range y) w059429.1
  obtain ⟨q₂, B, e, D₂, z₂, hB, w010438⟩ := o.w759409 k E n z (range y) F.fg F.tb (finite_range y)
  obtain rfl : P = n := by
    obtain ⟨ν, -⟩ := w929975 ⊤ (fun _ => trivial) fun _ _ => trivial
    have := (hA ν).2.2.1.tb.cardinalMk_eq_trdeg.trans F.tb.cardinalMk_eq_trdeg.symm
    simpa using this
  have w427552 : ∀ ν, IsFractionRing (A ν) E := fun ν =>
    w348245 (A ν) 1 (one_mem _) one_ne_zero _ (fun t ht => by rw [one_mul]; exact (hA ν).2.1 ht) w059429.1
  have w953869 : ∀ ν, IsFractionRing (B ν) E := fun ν => w348245 (B ν) (e ν) (hB ν).2.1 (hB ν).2.2.1 _ (hB ν).2.2.2.1 w059429.1
  choose w043933 w569935 using fun ν => ex (A ν) (hA ν).1 (w427552 ν)
  choose w741524 w493937 using fun ν => ex (B ν) (hB ν).1 (w953869 ν)
  have w763727 : ∀ p : ValuationSubring E → Prop, (∀ ν, {O ∈ w043933 ν | p O}.Finite) → (∀ ν, {O ∈ w741524 ν | p O}.Finite) →
      {O ∈ {O : ValuationSubring E | (∃ (u : Fin P → E) (i : Fin P), w220459 k O u i ∧ w369767 O (u i)) ∧
        ((∃ ν, O ∈ w043933 ν) ∨ (∃ ν, O ∈ w741524 ν) ∨ (¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0))} | p O}.Finite := by
    intro p h1 h2
    refine ((finite_iUnion h1).union ((finite_iUnion h2).union w059429.2.2)).subset ?_
    rintro O ⟨⟨-, ⟨ν, h⟩ | ⟨ν, h⟩ | h⟩, hp⟩
    · exact Or.inl (mem_iUnion.2 ⟨ν, h, hp⟩)
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨ν, h, hp⟩))
    · exact Or.inr (Or.inr h)
  have kf : ∀ (A : Subalgebra k E) (𝓛 : Set (ValuationSubring E)), w151962 A 𝓛 → A.FG → IsFractionRing A E →
      {O ∈ 𝓛 | ¬ ∀ j, w746031 (D j) O univ}.Finite := fun A 𝓛 c fg fr =>
    (finite_iUnion fun j => c.w070906 fg fr (D j)).subset fun O hO => by
      obtain ⟨j, hj⟩ := not_forall.1 hO.2
      exact mem_iUnion.2 ⟨j, hO.1, hj⟩
  refine ⟨_, fun O hO => hO.1, fun f => w763727 _ (fun ν => (w569935 ν).fin f) fun ν => (w493937 ν).fin f,
    w763727 _ (fun ν => kf _ _ (w569935 ν) (hA ν).1 (w427552 ν)) fun ν => kf _ _ (w493937 ν) (hB ν).1 (w953869 ν), fun M g H => ?_⟩
  have one : ∀ (O : ValuationSubring E) (π : E), (∀ i, y i ∈ O) → g * π ^ (M - M ⌈/⌉ μ O) = g := fun O π h => by
    rw [w059429.2.1 O h, ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
  have w873517 : ∀ O, w927134 k O → ∀ π, w369767 O π → w588642 D O M (g * π ^ M) 1 := by
    intro O hO π hπ
    obtain ⟨ν, sub, -, dt⟩ := w010438 O hO.2
    have e1 : (Matrix.of fun b i => D₂ ν b (z₂ ν i) / z₂ ν i).det = (∏ i, z₂ ν i)⁻¹ * w707046 (D₂ ν) (z₂ ν) := by
      rw [w707046, ← Finset.prod_inv_distrib, ← Matrix.det_mul_row]
      exact congrArg _ (Matrix.ext fun b i => div_eq_inv_mul _ _)
    rw [e1, w102136 F, map_mul, map_inv₀] at dt
    have e2 : O.valuation (w707046 (D₂ ν) z * w707046 D (z₂ ν)) = O.valuation (∏ i, z₂ ν i) := by
      rw [eq_inv_of_mul_eq_one_right dt, inv_inv]
    have w694113 : w707046 (D₂ ν) z * w707046 D (z₂ ν) ≠ 0 := fun h => by rw [h, map_zero, mul_zero] at dt; exact zero_ne_one dt
    have hq : g * w707046 (D₂ ν) z ^ M ∈ O := by
      refine v762676 o.w824676 F (w493937 ν) (D₂ ν) (fun b => ((hB ν).2.2.2.2 b).1) (left_ne_zero_of_mul w694113) _ (fun O' h' u i h1 h2 => ?_) O sub
      have w374330 := fun b => (w493937 ν).keep _ ((hB ν).2.2.2.2 b).1 O' h'
      have h3 := H O' ⟨⟨u, i, h1, h2⟩, Or.inr (Or.inl ⟨ν, h'⟩)⟩ (u i) h2
      obtain ⟨w726233, w582664⟩ := (w493937 ν).w726233 O' h'
      by_cases hy : ∀ i, y i ∈ O'
      · rw [one O' _ hy] at h3
        exact v675756 F _ O' w374330 h3
      · obtain ⟨j, hj⟩ := not_forall.1 hy
        have h4 : O'.valuation (e ν) < 1 := by
          refine lt_of_le_of_ne ((O'.valuation_le_one_iff _).2 (w582664 _ (hB ν).2.1)) fun h => hj ?_
          have h5 := (O'.valuation_le_one_iff _).2 (w582664 _ ((hB ν).2.2.2.1 _ ⟨j, rfl⟩))
          rwa [map_mul, h, one_mul, O'.valuation_le_one_iff] at h5
        have w911673 := ((o.w840570 k E F.fg (Fin P) z D F O' w726233).2.1 u i _ _ _ h1 h2).1 h3
        rw [one_mul] at w911673
        have w736026 := (o.w102785 k E F.fg (Fin P) O' u i h1).2.1
        exact w826084 F _ O' u (u i) h2.1 h2.2.1.le (w088351 _ O' u (fun a b => w374330 a _ (w736026 b)) i _ fun a => h2.2.2 _
          (v466447 O' w726233 _ (w374330 a) (e ν) (hB ν).2.2.1 h4 (w582664 _ ((hB ν).2.2.2.2 a).2) _ h2.2.1)) (Nat.sub_le _ _) w911673
    rcases o.w824676 k E F.fg (Fin P) z D F O hO with h | ⟨u, i, h1, h2⟩
    · rcases M with _ | M
      · rw [pow_zero] at hq ⊢
        exact w622566.2 ((O.valuation_le_one_iff _).2 hq)
      · exact w880513 h M _
    · obtain ⟨⟨D', F', -⟩, -⟩ := o.w676138 k E F.fg (Fin P) u h1.1
      obtain ⟨-, w736026, -, -, h3, -⟩ := o.w102785 k E F.fg (Fin P) O u i h1
      have h4 := (h3 D' F' (z₂ ν)).1
      rw [w102136 F' D] at e2 w694113
      have w271445 : 0 < O.valuation (w707046 D' (z₂ ν)) := O.valuation.pos_iff.2 (right_ne_zero_of_mul (right_ne_zero_of_mul w694113))
      rw [← map_prod, ← e2, map_mul, map_mul, map_mul, ← mul_assoc, mul_comm, mul_le_mul_iff_left₀ w271445] at h4
      refine ⟨u, w736026, ?_⟩
      have h5 := (O.valuation_le_one_iff _).2 hq
      rw [map_mul, map_pow] at h5 ⊢
      calc O.valuation g * O.valuation π ^ M ≤ O.valuation g * (O.valuation (w707046 (D₂ ν) z) * O.valuation (w707046 D u)) ^ M :=
            mul_le_mul' le_rfl (pow_le_pow_left' ((h2.2.2 π hπ.2.1).trans h4) M)
        _ = O.valuation g * O.valuation (w707046 (D₂ ν) z) ^ M * O.valuation (w707046 D u) ^ M := by rw [mul_pow, mul_assoc]
        _ ≤ 1 * O.valuation (w707046 D u) ^ M := mul_le_mul' h5 le_rfl
  intro O hO π hπ
  by_cases hy : ∀ i, y i ∈ O
  · rw [one O π hy]
    obtain ⟨ν, sub⟩ := w929975 O hO.2 (range_subset_iff.2 hy)
    obtain ⟨-, w989778, F', hz⟩ := hA ν
    have e1 : w707046 (D₁ ν) z * w707046 D (z₁ ν) = 1 := by
      rw [← w102136 F, w707046, ← Matrix.det_one (n := Fin P)]
      exact congrArg _ (Matrix.ext fun a b => by rw [Matrix.of_apply, F'.dual, Matrix.one_apply])
    have hq : g * w707046 (D₁ ν) z ^ M ∈ O := by
      refine v762676 o.w824676 F (w569935 ν) (D₁ ν) (fun b => (hz b).2.2) (left_ne_zero_of_mul_eq_one e1) _ (fun O' h' u i h1 h2 => ?_) O
        fun a ha => sub ha
      have h3 := H O' ⟨⟨u, i, h1, h2⟩, Or.inl ⟨ν, h'⟩⟩ (u i) h2
      rw [one O' _ fun j => ((w569935 ν).w726233 O' h').2 _ (w989778 ⟨j, rfl⟩)] at h3
      exact v675756 F _ O' (fun b => (w569935 ν).keep _ (hz b).2.2 O' h') h3
    refine ⟨z₁ ν, fun i => sub (hz i).1, ?_⟩
    have e2 : g = g * w707046 (D₁ ν) z ^ M * w707046 D (z₁ ν) ^ M := by rw [mul_assoc, ← mul_pow, e1, one_pow, mul_one]
    calc O.valuation g = O.valuation (g * w707046 (D₁ ν) z ^ M) * O.valuation (w707046 D (z₁ ν)) ^ M := by rw [← map_pow, ← map_mul, ← e2]
      _ ≤ _ := mul_le_mul' ((O.valuation_le_one_iff _).2 hq) le_rfl
  · by_cases hμ : μ O = 0
    · have := w873517 O hO π hπ
      simpa [hμ] using this
    · rcases o.w824676 k E F.fg (Fin P) z D F O hO with h | h
      · rcases M with _ | M
        · simpa using w873517 O hO π hπ
        · exact w880513 h M _
      · exact H O ⟨h, Or.inr (Or.inr ⟨hy, hμ⟩)⟩ π hπ

end w675311.K.w979360
