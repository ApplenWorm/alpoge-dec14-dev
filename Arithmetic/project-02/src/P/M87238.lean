import P.M31453

namespace w439130.v240138.w827953
open w563048.V IsLocalRing

theorem w916149 (h : w090445) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [w523590 k F]
    {A : Set (v921748 k F)} (hA : A.Finite) (M : ℤ) : ∃ (P : v921748 k F) (n : ℤ) (y : F), P ∉ A ∧ M ≤ n ∧ 0 < n ∧
      y ∈ w169090 (n • v749107 P) ∧ P.1 y = WithZero.exp n ∧ ∀ R ∈ A, R.1 y < 1 := by
  classical
  lift A to Finset (v921748 k F) using hA
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset A
  obtain ⟨n, h1, h2⟩ : ∃ n : ℤ, M ≤ n ∧ 2 * (w236986 k F : ℤ) + A.card + 1 ≤ n :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  set D : w385141 k F := n • v749107 P - ∑ Q ∈ A, v749107 Q with hD
  have d : D.degree = n - A.card := by simp [hD]
  have d' : (D - v749107 P).degree = n - A.card - 1 := by simp [d]
  have e := (h k F).1 D (by omega)
  have e' := (h k F).1 (D - v749107 P) (by omega)
  obtain ⟨y, hy, ny⟩ : ∃ y ∈ w169090 D, y ∉ w169090 (D - v749107 P) := by
    by_contra! c
    have : v750528 D ≤ v750528 (D - v749107 P) := Submodule.finrank_mono c
    omega
  refine ⟨P, n, y, hP, h1, by omega, w916034 (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp)) hy, ?_,
    fun R hR => (w459524.1 hy R).trans_lt ?_⟩
  · rw [w893083 hy ny]; simp [hD, Finsupp.single_apply, hP]
  · have ne : P ≠ R := fun c => hP (c ▸ hR)
    have : D R = -1 := by simp [hD, Finsupp.single_apply, ne, Finset.mem_coe.1 hR]
    rw [this, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
  {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → v921748 K L}

open Classical in
theorem w406570 (h : w142907) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : w984841 W f Q)
    (P : ∀ V : v005280 L W, v921748 (ResidueField W) V.v760515) (n : v005280 L W → ℤ) (hn : ∀ V, 0 ≤ n V)
    (hP : ∀ V, (⟨V, P V⟩ : v782116 L W) ∉ ν.N) (s : Finset (v005280 L W)) (hs : ∀ V ∈ s, V ∈ w037300 W f) :
    ∃ c : w590459 W f, 0 ≤ c.D ∧ ∀ V, c.E V = if V ∈ s then n V • v749107 (P V) else 0 := by
  obtain ⟨-, ⟨c₀, -⟩, add⟩ := h.sections K L W hW f ν.tr
  obtain ⟨-, -, -, hb, -⟩ := h.basic K L W hW
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c, -, e, e'⟩ := add c₀ c₀ (-1)
    exact ⟨c, by simp [e], fun V => by simp [e']⟩
  | insert V s w899990 ih =>
    obtain ⟨c, d, e⟩ := ih fun V' a => hs V' (Finset.mem_insert_of_mem a)
    obtain ⟨R, hR⟩ := (h.w354023 K L W hW f ν.tr _ (hb ⟨V, P V⟩).1 ((hb ⟨V, P V⟩).2 f).1).2.1
    obtain ⟨⟨c', d', e₁, e₂⟩, -⟩ :=
      (h.w069986 K L W hW f m Q ν).2 ⟨V, P V⟩ (hs V (Finset.mem_insert_self _ _)) (hP V) R hR
    obtain ⟨c'', -, d'', e''⟩ := add c c' (n V)
    refine ⟨c'', ?_, fun V' => ?_⟩
    · rw [d'', d']; exact add_nonneg d (smul_nonneg (hn V) (by simp))
    · rw [e'', e]
      by_cases a : V' = V
      · subst a
        rw [ite_eq_right w899990, ite_eq_left (Finset.mem_insert_self _ _), zero_add]; exact congrArg _ e₁
      · simp [e₂ V' a, a]

theorem v768555 (h : w142907) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : w984841 W f Q) {V₀ : v005280 L W}
    (h₀ : V₀ ∈ w037300 W f) (g₀ : V₀.g = 0)
    (self : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 = V₀ → b'.1 = V₀ → b.v807956 f = b'.v807956 f → b = b') :
    ∃ x, ¬ w492574 K V₀.V x ∧ (∀ V ∈ w037300 W f, V ≠ V₀ → w492574 K V.V x) ∧
      ∀ U, w652623 W U → x ∈ v807956 W f U ∨ x⁻¹ ∈ v807956 W f U := by
  classical
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  have fn : ∀ V : v005280 L W, w523590 (ResidueField W) V.v760515 := fun V => (hV V).1
  have fin := (h.closure K L W hW f ν.tr).1.subset (Set.sdiff_subset (t := {V₀}))
  have w427552 : ∀ V : v005280 L W, {p : v921748 (ResidueField W) V.v760515 | (⟨V, p⟩ : v782116 L W) ∈ ν.N}.Finite := fun V =>
    Set.Finite.preimage (f := fun p : v921748 (ResidueField W) V.v760515 => (⟨V, p⟩ : v782116 L W)) (s := ↑ν.N)
      (fun p _ q _ e => by cases e; rfl) ν.N.finite_toSet
  choose P n y hP h1 h2 hy ex z using fun V : v005280 L W =>
    w916149 h.w515110 (k := ResidueField W) (F := V.v760515) (w427552 V) (2 * V.g - 1 + ν.v259673 V)
  obtain ⟨c, d, e⟩ :=
    w406570 h hW ν P n (fun V => (h2 V).le) hP fin.toFinset fun V a => (fin.mem_toFinset.1 a).1
  have e₀ : c.E V₀ = 0 := by simp [e]
  have e₁ : ∀ V ∈ w037300 W f, V ≠ V₀ → c.E V = n V • v749107 (P V) := fun V a b => by simp [e, a, b]
  have w514042 : ∀ b : v782116 L W, b.1 ∈ w037300 W f → b.2.1 (b.1.v040221 (c.t (b.v807956 f))) = WithZero.exp (c.E b.1 b.2) :=
    fun b a => by rw [c.closed b a]; exact b.2.w719894 (b.1.w341591.2 (c.unit b a))
  have e₂ : ∀ b : v782116 L W, b.1 ∈ w037300 W f → b.1 = V₀ ∨ b.2 ≠ P b.1 → c.E b.1 b.2 = 0 := fun ⟨V, p⟩ a o => by
    by_cases a' : V = V₀
    · subst a'; simp [e₀]
    · simp [e₁ V a a', (o.resolve_left a').symm]
  have node : ∀ b ∈ ν.N, b.2.ev ((if b.1 = V₀ then 0 else y b.1) / b.1.v040221 (c.t (b.v807956 f))) = 0 := fun b a => by
    refine b.2.w362701 ?_
    rw [map_zero, sub_zero, map_div₀, w514042 b (ν.on b a), e₂ b (ν.on b a) (.inr fun q => hP b.1 (q ▸ a)),
      WithZero.exp_zero, div_one]
    split_ifs
    · simp
    · exact z b.1 b.2 a
  obtain ⟨x, w600782, hx⟩ := h.lift K L W hW f m Q ν c {V₀} (by simp [g₀, e₀]) self
    (fun V a b => by simpa [e₁ V a b] using h1 V) (fun V => if V = V₀ then 0 else y V) ⟨fun V a => by
      beta_reduce
      split_ifs with b
      · exact zero_mem _
      · exact e₁ V a b ▸ hy V, fun b b' a a' l => by
      by_cases q : b = b'
      · subst q; rfl
      · have two := (h.exact K L W hW f m Q ν).2.1
        exact (node b (two b b' a a' l q).1).trans (node b' (two b' b a' a l.symm (Ne.symm q)).1).symm⟩
  refine ⟨x, fun a => ?_, fun V a b => ((hV V).2.2.1 x).2 ?_, fun U hU => ?_⟩
  · have := ((hV V₀).2.2.1 x).1 a
    rw [(hx V₀ h₀).2, ite_eq_left rfl] at this
    exact this isAlgebraic_zero
  · rw [(hx V a).2, ite_eq_right b]
    refine w380809 (P V) (fun q => by simpa [q] using (ex V).symm) ?_
    rw [ex, ← WithZero.exp_zero, Ne, WithZero.exp_inj]; exact (h2 V).ne'
  by_cases mv : w492574 K U f
  · rw [(h.w868155 K L W hW f ν.tr U hU).2.2.2.2.2.1 mv]; exact U.mem_or_inv_mem x
  obtain ⟨b, w841755, l⟩ := (h.w354023 K L W hW f ν.tr U hU mv).1
  rw [← l]
  obtain ⟨t0, sec⟩ := (h.sections K L W hW f ν.tr).1 c
  obtain ⟨-, -, le, inv, -⟩ := h.w868155 K L W hW f ν.tr _ (hb b).1
  have t0 : c.t (b.v807956 f) ≠ 0 := t0 _ (hb b).1 ((hb b).2 f).1
  have a₁ : x / c.t (b.v807956 f) ∈ b.v807956 f := (sec x w600782 fun V a => (hx V a).1).1 _ (hb b).1 ((hb b).2 f).1
  have a₂ : 1 / c.t (b.v807956 f) ∈ b.v807956 f := (sec 1 (w916034 d (w459524.2 fun _ => by simp)) fun V _ => one_mem _).1 _
    (hb b).1 ((hb b).2 f).1
  have unit : ∀ w ∈ b.1.V, w / c.t (b.v807956 f) ∈ b.v807956 f → b.2.1 (b.1.v040221 w) = WithZero.exp (c.E b.1 b.2) →
      (w / c.t (b.v807956 f))⁻¹ ∈ b.v807956 f := fun w a a' q => by
    refine inv _ a' (((b.ring.valuation_le_one_iff _).2 (le a')).antisymm (not_lt.1 fun s => ?_))
    have := (((hb b).2 _).2.2.1 s).2
    rw [b.1.w902229 a (c.unit b w841755), map_div₀, q, w514042 b w841755, div_self (by simp)] at this
    exact lt_irrefl _ this
  by_cases o : b.1 = V₀ ∨ b.2 ≠ P b.1
  · have := mul_mem a₁ (unit 1 (one_mem _) a₂ (by rw [e₂ b w841755 o, b.1.w668737]; simp))
    exact .inl (by simpa [t0] using this)
  · push Not at o
    have := mul_mem a₂ (unit x (hx _ w841755).1 a₁ (by rw [(hx _ w841755).2, ite_eq_right o.1, e₁ _ w841755 o.1, o.2, ex]; simp))
    exact .inr (by simpa [t0, div_eq_mul_inv] using this)

theorem w606717 (h : w142907) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : w984841 W f Q) {V₀ V₁ : v005280 L W}
    (h₀ : V₀ ∈ w037300 W f) (h₁ : V₁ ∈ w037300 W f) (ne : V₁ ≠ V₀) (g₀ : V₀.g = 0)
    (self : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 = V₀ → b'.1 = V₀ → b.v807956 f = b'.v807956 f → b = b') :
    ∃ x, Transcendental K x ∧ w037300 W x = w037300 W f \ {V₀} ∧
      (∀ b b' : v782116 L W, b.v807956 f = b'.v807956 f → b.v807956 x = b'.v807956 x) ∧
      (∀ j, (ν.w538610 j).v807956 x = v807956 W x (w404988 W (Q j))) ∧
      ∀ b b' : v782116 L W, b.1 = V₀ → b'.1 = V₀ → b.v807956 x = b'.v807956 x := by
  obtain ⟨x, n₀, mv, reg⟩ := v768555 h hW ν h₀ g₀ self
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  have tr : Transcendental K x := ((hV V₁).2.2.2 x (mv V₁ h₁ ne)).1
  have keep := fun U hU => ((h.w868155 K L W hW f ν.tr U hU).2.2.2.2.2.2.2.2 x tr (reg U hU)).2
  have one : ∀ b : v782116 L W, b.1 = V₀ → v807956 W x V₀.V = b.v807956 x := fun ⟨V, p⟩ a => by
    obtain rfl : V = V₀ := a
    obtain ⟨-, -, le, -, -, -, val, eq, -⟩ := h.w868155 K L W hW x tr V.V V.above
    refine (eq _ (hb ⟨V, p⟩).1).2 fun z hz => ⟨((hb ⟨V, p⟩).2 z).2.1.2 ⟨le hz, ?_⟩,
      fun s => ((hb ⟨V, p⟩).2 z).2.2.2 ⟨le hz, ?_⟩⟩
    · obtain ⟨a, ha, s⟩ := val n₀ z hz
      have a' := (V.above a).2 ha
      have := (V.w149667 (sub_mem (le hz) a')).2 s
      rw [V.w286203 (le hz) a', sub_eq_zero, V.w369072 ⟨a, ha⟩] at this
      change p.1 (V.v040221 z) ≤ 1
      rw [this]; exact w425345 p _
    · change p.1 (V.v040221 z) < 1
      rw [(V.w149667 (le hz)).2 s]; simp
  refine ⟨x, tr, Set.ext fun V => ⟨fun a => ⟨by_contra fun c => ?_, fun e => n₀ (e ▸ a)⟩, fun a => mv V a.1 a.2⟩,
    fun b b' => keep _ (hb b).1 _ (hb b').1, fun j => keep _ (hb _).1 _ (hQ _).1 (ν.centre j),
    fun b b' a a' => (one b a).symm.trans (one b' a')⟩
  have val := (h.w868155 K L W hW f ν.tr V.V V.above).2.2.2.2.2.2.1 c
  rcases reg V.V V.above with r | r
  · obtain ⟨_, -, s⟩ := val _ r
    exact s.not_ge (a.2 _)
  · obtain ⟨_, -, s⟩ := val _ r
    rw [← (h.closure K L W hW x tr).2.2.1] at a
    exact s.not_ge (a.2 _)

end w439130.v240138.w827953
