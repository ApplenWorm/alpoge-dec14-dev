import P.M66182

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747

namespace w171244

theorem w934609 {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' : Set (v506607 m)} {S : Set (v506607 M)} (hS : ∀ y ∈ S', w946033 ι y ∈ S) {L : ℝ}
    {p q : v506607 m} (h : v887503 S' L p q) :
    v887503 S L (w946033 ι p) (w946033 ι q) := by
  induction h with
  | refl p c hc =>
    rw [w131118 hι]
    exact v887503.refl _ c hc
  | step L p X a c hX w356625 ha hc _ ih =>
    rw [w131118 hι]
    refine v887503.step L (w946033 ι p) (fun z => w946033 ι (X z)) a c ?_
      (fun z hz => hS _ (w356625 z hz)) ha hc ih
    refine differentiableOn_pi.2 fun i => ?_
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      simp only [w047822 hι]
      exact differentiableOn_pi.1 hX j
    · simp only [w734000 _ hi]
      exact differentiableOn_const 0

theorem w611178 {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' Δ' : Set (v506607 m)} {S Δ : Set (v506607 M)} (hS : ∀ y ∈ S', w946033 ι y ∈ S)
    (hΔ : ∀ y ∈ S', w946033 ι y ∈ Δ → y ∈ Δ') (h : w910908 S Δ) :
    w910908 S' Δ' := by
  intro p hp q hq hch
  rcases h _ (hS p hp) _ (hS q hq)
      (fun ε hε => (hch ε hε).imp fun L hL => ⟨hL.1, w934609 hι hS hL.2⟩) with
    ⟨c, hc⟩ | ⟨w057951, w863564⟩
  · exact Or.inl ⟨c, w628467 hι (hc.trans (w131118 hι c p).symm)⟩
  · exact Or.inr ⟨hΔ p hp w057951, hΔ q hq w863564⟩

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem w280190 {Y : v827334 k K} {y : Fin (Y.M + 1) → L} (hy : w733592.w405265 Y y)
    {a : L} (ha : a ≠ 0) : w733592.w405265 Y (a • y) := by
  refine ⟨smul_ne_zero ha hy.1, fun G e hG w860779 => ?_⟩
  rw [w933697.w465852 hG, hy.2 G e hG w860779, mul_zero]

theorem w220264 {m s d : ℕ} {g : Fin s → MvPolynomial (Fin (m + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) {y : Fin (m + 1) → L} {O : ValuationSubring L}
    (h : w193029 g d y O)
    {a : L} (ha : a ≠ 0) : w193029 g d (a • y) O := by
  intro b hb w775088
  have hb' : y b ≠ 0 := fun h0 => hb (by simp [h0])
  obtain ⟨l, hl⟩ := h b hb' fun i => by
    have := w775088 i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha] using this
  refine ⟨l, ?_⟩
  rwa [w933697.w465852 (hg l), Pi.smul_apply, smul_eq_mul, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero d ha)]

theorem w531765 {F : Type} [Field F] [Algebra k F] (V : w475708 F) {m s d : ℕ}
    {ι : Fin (m + 1) → Fin (V.M + 1)} (hι : Function.Injective ι)
    (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
    (g : Fin s → MvPolynomial (Fin (V.M + 1)) k) {x : Fin (V.M + 1) → F} (hx : V.w884527 x)
    {O : ValuationSubring F} (h : w193029 g d x O) :
    w193029 (fun l => w013096 ι (map (algebraMap k F) (g l))) d (x ∘ ι) O := by
  intro b hb w775088
  obtain ⟨l, hl⟩ := h (ι b) hb fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact w775088 j
    · rw [w142803 V hS hx hi, zero_div]
      exact zero_mem O
  refine ⟨l, ?_⟩
  rwa [w796554 hι, w173792 V hS hι hx, aeval_map_algebraMap]

end w171244

open w171244 in
theorem w920064 : w782177 := by
  intro w833823 hC w209814 k _ _ _ N s d G H g hk hGH hg w635002 F _ _ _ T
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, w592256, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep P = 0) ↔ P ∈ V.ideal) := by
    intro P e hP
    have h := (hQ P e hP).1
    rwa [w009046.w353932] at h
  have w656565 : ∀ x ∈ Q, V.w884527 x.rep := fun x hx =>
    w100318 V x.rep_nonzero fun P e hP w161318 => (key P e hP).2 w161318 x hx
  obtain ⟨m, ι, hι, hS⟩ : ∃ (m : ℕ) (ι : Fin (m + 1) → Fin (V.M + 1)),
      Function.Injective ι ∧ ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι := by
    classical
    obtain ⟨b, hb⟩ := V.relevant
    set S := Finset.univ.filter fun i : Fin (V.M + 1) => X i ∉ V.ideal
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨b, by simp [S, hb]⟩)
    refine ⟨m, S.orderEmbOfFin hm, (S.orderEmbOfFin hm).injective, fun i => ?_⟩
    rw [Finset.range_orderEmbOfFin]
    simp [S]
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have w148780 : ∀ f ∈ G, map (algebraMap k F) f ∈ V.ideal := by
    intro f hf
    obtain ⟨e, he⟩ := hGH f (Or.inl hf)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 f hf
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, w761201⟩ := (hQP hx₀).2.1
  obtain ⟨e, he⟩ := hGH h (Or.inr hH)
  have w223575 : map (algebraMap k F) h ∉ V.ideal := fun hm => w761201 (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  obtain ⟨l₀, hl₀⟩ : ∃ l, map (algebraMap k F) (g l) ∉ V.ideal := by
    obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact x₀.rep_nonzero (funext hcon)
    obtain ⟨l, hl⟩ := (hQP hx₀).2.2 ⊤ (fun c _ => ValuationSubring.mem_top c) b hb
      fun i => ValuationSubring.mem_top _
    refine ⟨l, fun hm => ?_⟩
    have h0 : aeval x₀.rep (g l) = 0 := by
      rw [← aeval_map_algebraMap F]
      exact (key _ d ((hg l).map _)).2 hm x₀ hx₀
    rw [h0, zero_div, map_zero] at hl
    simp at hl
  let Y := v452872 V hS
  let g' : Fin s → MvPolynomial (Fin (m + 1)) F := fun l =>
    w013096 ι (map (algebraMap k F) (g l))
  let G' : MvPolynomial (Fin (m + 1)) F := w013096 ι (map (algebraMap k F) h)
  have hg' : ∀ l, (g' l).IsHomogeneous d := fun l => w634024 hι ((hg l).map _)
  have w154073 : G'.IsHomogeneous e := w634024 hι (he.map _)
  have w568271 : ∃ l, aeval Y.x (g' l) ≠ 0 :=
    ⟨l₀, fun h0 =>
      hl₀ ((w520985 V hS hι ((hg l₀).map _)).1 h0)⟩
  have w369139 : aeval Y.x G' ≠ 0 := fun h0 =>
    w223575 ((w520985 V hS hι (he.map _)).1 h0)
  have w245098 : w910908
      {y : v506607 (Y.M + 1) | w733592.w405265 Y y ∧ ∃ l, aeval y (g' l) ≠ 0}
      {y | aeval y G' = 0} := by
    refine w611178 hι ?_ ?_ w635002
    · rintro y ⟨hy, l, hl⟩
      have hP := w498896 V hS hι hy
      refine ⟨hP.1, fun f hf => ?_, l, ?_⟩
      · have := hP.2 _ (w148780 f hf)
        rwa [aeval_map_algebraMap] at this
      · rwa [w796554 hι, aeval_map_algebraMap] at hl
    · rintro y - hΔ
      change aeval y G' = 0
      rw [w796554 hι, aeval_map_algebraMap]
      exact hΔ h hH
  have w232560 := w209814 F V.v777681 Y n s d e g' G' hn w592256 hg' w568271 w154073 w369139 w245098
  have hF : (⊤ : IntermediateField ℚ F).FG :=
    w042943.w283196 k F hk
  obtain ⟨G'', e'', w882806, w450734, hfin⟩ := w833823 F V.v777681 Y n s d g' hn hF hg' w568271 w232560
  have w539228 := hfin F T (IntermediateField.fg_top F F)
  classical
  let π : Projectivization F (Fin (V.M + 1) → F) → Projectivization F (Fin (m + 1) → F) :=
    fun x => if hx : x.rep ∘ ι = 0 then
      Projectivization.mk F (fun _ => 1) fun h1 => one_ne_zero (congrFun h1 0)
    else Projectivization.mk F (x.rep ∘ ι) hx
  have w076396 : {x ∈ Q | aeval (x.rep ∘ ι) G'' ≠ 0}.Finite := by
    refine Set.Finite.of_injOn (f := π) ?_ ?_ w539228
    · rintro x ⟨hx, hx0⟩
      have hxp := w134927 V hS hι (w656565 x hx)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (x.rep ∘ ι) hxp.1
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hxp.1 := by simp [π, hxp.1]
      rw [hπ]
      change _ ∧ _ ∧ _
      rw [← ha, Units.smul_def]
      refine ⟨w280190 hxp a.ne_zero, ?_, fun O hO => ?_⟩
      · rw [w933697.w465852 w882806]
        exact mul_ne_zero (pow_ne_zero _ a.ne_zero) hx0
      · exact w220264 hg'
          (w531765 V hι hS g (w656565 x hx) ((hQP hx).2.2 O hO)) a.ne_zero
    · rintro x ⟨hx, -⟩ x' ⟨hx', -⟩ hxx
      have hp := w134927 V hS hι (w656565 x hx)
      have hp' := w134927 V hS hι (w656565 x' hx')
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hp.1 := by simp [π, hp.1]
      have hπ' : π x' = Projectivization.mk F (x'.rep ∘ ι) hp'.1 := by simp [π, hp'.1]
      rw [hπ, hπ'] at hxx
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ hp.1 hp'.1).1 hxx
      rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x']
      refine (Projectivization.mk_eq_mk_iff F _ _ x.rep_nonzero x'.rep_nonzero).2 ⟨a, ?_⟩
      calc a • x'.rep = a • w946033 ι (x'.rep ∘ ι) := by
            rw [w173792 V hS hι (w656565 x' hx')]
        _ = w946033 ι (a • (x'.rep ∘ ι)) := by
            rw [Units.smul_def, Units.smul_def, w131118 hι]
        _ = w946033 ι (x.rep ∘ ι) := by rw [ha]
        _ = x.rep := w173792 V hS hι (w656565 x hx)
  have w400739 : {x ∈ Q | aeval x.rep (rename ι G'') = 0}.Infinite := by
    intro hfz
    refine (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2 ((hfz.union w076396).subset fun x hx => ?_)
    by_cases h0 : aeval (x.rep ∘ ι) G'' = 0
    · exact Or.inl ⟨hx, by rwa [aeval_rename]⟩
    · exact Or.inr ⟨hx, h0⟩
  have w264725 := (hQ (rename ι G'') e'' w882806.rename_isHomogeneous).2.1 w400739
  have w994600 := (key _ e'' w882806.rename_isHomogeneous).1 w264725
  exact w450734 ((w964460 V hS hι w882806).2 w994600)

end w439130.w772194.v795747
