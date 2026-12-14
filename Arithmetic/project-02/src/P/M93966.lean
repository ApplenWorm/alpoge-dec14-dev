import P.M31453

noncomputable section
namespace w439130.v240138.w407899
open w563048.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem w261902 {X : Type} (D : X →₀ ℤ) (P : X) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def]; rfl

theorem w600353 {U : ValuationSubring L} {φ x : L} (hφ : φ ∈ ({f, f⁻¹} : Set L)) (w458117 : φ ∈ U)
    (hx : x ∈ w163803 W.toSubring φ) : x ∈ v807956 W f U :=
  Subring.subset_closure ⟨φ, hφ, w458117, 1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩

theorem w433468 (φ : L) : φ ∈ w163803 W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨φ, w551681 rfl⟩

theorem w264471 (φ : L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ w163803 W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨algebraMap K L a, w394308 ha⟩

theorem w296154 {U : ValuationSubring L} (hfU : f ∈ U) : f ∈ v807956 W f U :=
  w600353 (Set.mem_insert _ _) hfU (w433468 f)

theorem w428249 (U : ValuationSubring L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ v807956 W f U := by
  rcases U.mem_or_inv_mem f with h | h
  · exact w600353 (Set.mem_insert _ _) h (w264471 f ha)
  · exact w600353 (Set.mem_insert_of_mem _ rfl) h (w264471 _ ha)

theorem w096968 (V : v005280 L W) {x : L} (hx : V.V.valuation x = 1) (n : ℤ) :
    V.v040221 (x ^ n) = V.v040221 x ^ n := by
  have hm : x ∈ V.V := (V.V.valuation_le_one_iff _).1 hx.le
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact V.w297342 hm n
  · rw [zpow_negSucc, zpow_negSucc, V.w675989 (by rw [map_pow, hx, one_pow]), V.w297342 hm]

theorem w464624 (b : v782116 L W) {y : L} (hy : y ∈ b.1.V) {a : K} (ha : a ∈ W)
    (hlt : b.2.1 (b.1.v040221 (y - algebraMap K L a)) < 1) : b.2.ev (b.1.v040221 y) = residue W ⟨a, ha⟩ := by
  apply v921748.w362701
  rwa [b.1.w286203 hy ((b.1.above a).2 ha),
    show b.1.v040221 (algebraMap K L a) = _ from b.1.w369072 ⟨a, ha⟩] at hlt

variable [IsAlgClosed K] [CharZero K] [w523590 K L] (h : w894072)
  (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f)

include h hW hf in
theorem w108912 (c : w590459 W f) {U : ValuationSubring L} (hU : w652623 W U) (hm : ¬ w492574 K U f) :
    c.t (v807956 W f U) ≠ 0 := by
  obtain ⟨b, hb, hbl⟩ := (h.w354023 K L W hW f hf U hU hm).1
  intro e
  have := c.unit b hb
  rw [hbl, e, map_zero] at this
  exact zero_ne_one this

include h hW hf in
theorem v863220 (c : w590459 W f) {x : L} (hx : x ∈ w169090 c.D) (hV : ∀ V ∈ w037300 W f, x ∈ V.V)
    {U : ValuationSubring L} (hU : w652623 W U) (hm : ¬ w492574 K U f) : x / c.t (v807956 W f U) ∈ v807956 W f U := by
  have ht := w108912 h hW hf c hU hm
  refine h.locality K L W hW f hf U hU hm _ (fun b hb hbl => ?_) (fun Q hQ => ?_)
  · have hu := c.unit b hb
    rw [hbl] at hu
    have hi : (c.t (v807956 W f U))⁻¹ ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])
    rw [div_eq_mul_inv]
    exact mul_mem (hV _ hb) hi
  · have hg := c.w630204 Q
    rw [hQ] at hg
    by_cases x0 : x = 0
    · simp [x0]
    have hx' := (w904456 x0).1 hx Q
    rw [← v921748.w866371, div_eq_mul_inv, v921748.v232594 _ x0 (inv_ne_zero ht), ← zpow_neg_one, v921748.w674486]
    linarith

include h hW hf in
theorem w489975 (c : w590459 W f) {x : L} (hx : x ∈ w169090 c.D) (hV : ∀ V ∈ w037300 W f, x ∈ V.V)
    (b : v782116 L W) (hb : b.1 ∈ w037300 W f) :
    x / c.t (b.v807956 f) ∈ v807956 W f b.ring ∧ b.1.V.valuation (c.t (b.v807956 f)) = 1 ∧
      b.1.v040221 (x / c.t (b.v807956 f)) = b.1.v040221 x / b.1.v040221 (c.t (b.v807956 f)) := by
  have hB := (h.basic K L W hW).2.2.2.1 b
  exact ⟨v863220 h hW hf c hx hV hB.1 (hB.2 f).1, c.unit b hb, b.1.w902229 (hV _ hb) (c.unit b hb)⟩

include h hW hf in
theorem w500734 (c : w590459 W f) {x : L} (hx : x ∈ w169090 c.D) (hV : ∀ V ∈ w037300 W f, x ∈ V.V) :
    c.w650763 fun V => V.v040221 x := by
  have := (h.basic K L W hW).1
  refine ⟨fun V hV' => ?_, fun b b' hb hb' hl => ?_⟩
  · have := ((h.basic K L W hW).2.2.1 V).1
    rw [w459524]
    intro P
    obtain ⟨hy, hu, hr⟩ := w489975 h hW hf c hx hV ⟨V, P⟩ hV'
    have hB := (h.basic K L W hW).2.2.2.1 ⟨V, P⟩
    have hle := ((hB.2 _).2.1.1 ((h.w868155 K L W hW f hf _ hB.1).2.2.1 hy)).2
    rw [hr] at hle
    have w005232 : c.E V P = -P.v121985 (V.v040221 (c.t (v782116.v807956 ⟨V, P⟩ f))) := c.closed ⟨V, P⟩ hV'
    have t0 : V.v040221 (c.t (v782116.v807956 ⟨V, P⟩ f)) ≠ 0 := V.w341591.2 hu
    rw [w005232, ← P.w719894 t0]
    calc P.1 (V.v040221 x)
        = P.1 (V.v040221 x / V.v040221 (c.t (v782116.v807956 ⟨V, P⟩ f))) * P.1 (V.v040221 (c.t (v782116.v807956 ⟨V, P⟩ f))) := by
          rw [← map_mul, div_mul_cancel₀ _ t0]
      _ ≤ _ := mul_le_of_le_one_left' hle
  · obtain ⟨hy, -, hr⟩ := w489975 h hW hf c hx hV b hb
    obtain ⟨-, -, hr'⟩ := w489975 h hW hf c hx hV b' hb'
    have hl' : v807956 W f b.ring = v807956 W f b'.ring := hl
    rw [← hr, ← hr', ← hl]
    have hB := (h.basic K L W hW).2.2.2.1 b
    have hB' := (h.basic K L W hW).2.2.2.1 b'
    have w676101 := h.w868155 K L W hW f hf b.ring hB.1
    obtain ⟨a, ha, hlt⟩ := w676101.2.2.2.2.2.2.1 (hB.2 f).1 _ hy
    have hya : x / c.t (b.v807956 f) - algebraMap K L a ∈ v807956 W f b.ring :=
      Subring.sub_mem _ hy (w428249 _ ha)
    have hlt' := ((w676101.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hya).2 hlt
    have hy' : x / c.t (b.v807956 f) ∈ b'.ring := ((w676101.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hy).1
    have e1 := (hB.2 _).2.2.1 hlt
    have e2 := (hB'.2 _).2.2.1 hlt'
    rw [w464624 b ((hB.2 _).2.1.1 (w676101.2.2.1 hy)).1 ha e1.2, w464624 b' ((hB'.2 _).2.1.1 hy').1 ha e2.2]

include h hW hf in
theorem w893157 : ∃ c : w590459 W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (w269440 K f)⁻ ∧
    ∀ V ∈ w037300 W f, c.E V = (w269440 (ResidueField W) (V.v040221 f))⁻ := by
  have := (h.basic K L W hW).1
  have w085608 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  refine ⟨⟨fun O => if f ∈ O then 1 else f, (w269440 K f)⁻, fun V => (w269440 (ResidueField W) (V.v040221 f))⁻,
    fun b hb => ?_, fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ _ => rfl⟩
  · have hb' : w492574 K b.1.V f := hb
    try dsimp only
    split_ifs
    · exact map_one _
    · exact le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    try dsimp only
    rw [w261902, w042603]
    split_ifs with hfl
    · have h1 := ((hs.2 f).2.1.1 ((h.w868155 K L W hW f hf _ hs.1).2.2.1 hfl)).1
      have h2 := (Q.w866371 f).2 h1
      rw [show Q.v121985 (1 : L) = 0 by simp [v921748.v121985]]
      omega
    · have : Q.v121985 f ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hlt := (Q.v456744 w085608).1 hc
        exact hfl (w296154 ((hs.2 f).2.1.2 ⟨hlt.le, by rw [(Q.w406644 hlt.le).2 hlt]; exact W.zero_mem⟩))
      omega
  · have hb' : w492574 K b.1.V f := hb
    have := ((h.basic K L W hW).2.2.1 b.1).1
    have hB := (h.basic K L W hW).2.2.2.1 b
    have w676101 := h.w868155 K L W hW f hf _ hB.1
    try dsimp only
    rw [w261902, w042603]
    split_ifs with hfl
    · have h1 := ((hB.2 f).2.1.1 (w676101.2.2.1 hfl)).2
      have h2 := (b.2.w866371 _).2 h1
      rw [b.1.w668737, show b.2.v121985 (1 : b.1.v760515) = 0 by simp [v921748.v121985]]
      omega
    · have : b.2.v121985 (b.1.v040221 f) ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hu : b.1.V.valuation f = 1 :=
          le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
        have hlt := (b.2.v456744 (b.1.w341591.2 hu)).1 hc
        exact hfl (w296154 ((hB.2 f).2.1.2 ⟨hb'.1, hlt.le⟩))
      omega

include h hW hf in
theorem w754899 (c c' : w590459 W f) (n : ℤ) : ∃ c'' : w590459 W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧
    c''.D = c.D + n • c'.D ∧ ∀ V, c''.E V = c.E V + n • c'.E V := by
  refine ⟨⟨fun O => c.t O * c'.t O ^ n, c.D + n • c'.D, fun V => c.E V + n • c'.E V, fun b hb => ?_,
    fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ => rfl⟩
  · simp only [map_mul, map_zpow₀, c.unit b hb, c'.unit b hb, one_zpow, one_mul]
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    have t0 := w108912 h hW hf c hs.1 (hs.2 f).1
    have w579078 := w108912 h hW hf c' hs.1 (hs.2 f).1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.w630204 Q, c'.w630204 Q]
    rw [v921748.v232594 _ t0 (zpow_ne_zero _ w579078), v921748.w674486]
    ring
  · have hu := c.unit b hb
    have hu' := c'.unit b hb
    have m1 := (b.1.V.valuation_le_one_iff _).1 hu.le
    have w066881 : c'.t (b.v807956 f) ^ n ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_zpow₀, hu', one_zpow])
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.closed b hb, c'.closed b hb]
    rw [b.1.w574632 m1 w066881, w096968 _ hu', v921748.v232594 _ (b.1.w341591.2 hu)
      (zpow_ne_zero _ (b.1.w341591.2 hu')), v921748.w674486]
    ring

end w407899

theorem w913305 (h : w894072) : v768034 := by
  unfold v768034 w912152 w253974 w373576
  intro K L _ _ _ _ _ _ W hW f hf
  exact ⟨fun c => ⟨fun U hU hm => w407899.w108912 h hW hf c hU hm, fun x hx hV =>
    ⟨fun U hU hm => w407899.v863220 h hW hf c hx hV hU hm, w407899.w500734 h hW hf c hx hV⟩⟩,
    w407899.w893157 h hW hf, fun c c' n => w407899.w754899 h hW hf c c' n⟩

end w439130.v240138
