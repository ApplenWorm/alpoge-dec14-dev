import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w999830

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem v011502 {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} (φ : W →ₗ[F] F)
    (c : V.ValueGroup) {T : Set W} (hT : ∀ g ∈ T, V.valuation (φ g) ≤ c) {g : W}
    (hg : g ∈ Submodule.span V T) : V.valuation (φ g) ≤ c := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    have : a • x = (a : F) • x := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem w873980 {S : w753444 L} (M : w289150 Ω F S) (β : S.w931005) : M.v129527 (S.w224517 β) = M.v129527 β := by
  ext a
  simp only [w289150.v129527, w289150.Over, S.w460929]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem w842525 {S : w753444 L} {β : S.w931005} : β ∈ S.v259673 ↔ S.w224517 β ≠ β := by
  simp [w753444.v259673]

theorem w093545 {S : w753444 L} {β : S.w931005} : S.w224517 β ∈ S.v259673 ↔ β ∈ S.v259673 := by
  rw [w842525, w842525, S.w460929, ne_comm]

theorem w154774 {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 := by
  have h0 : algebraMap Ω F c ≠ 0 := by simpa using hc
  refine le_antisymm ((V.valuation_le_one_iff _).2 (hV c)) ?_
  rw [← map_one V.valuation, v759039 V h0, one_div, ← map_inv₀]
  exact hV _

theorem w499480 [w030724 Ω F] (k : w032377) (w265582 : w606030) {t : Ω} (hB : v696127 L t) {X : Frame Ω F} {b : w267866 L t}
    {S : w753444 L} {M : w289150 Ω F S} (pre : w690427 b.1 M) (V : ValuationSubring F) (hV : ∀ a, algebraMap Ω F a ∈ V) :
    ∃ β, (∀ a ∈ M.v129527 β, a ∈ V) ∧ (V = ⊤ ∨ ∃ y : w877358 Ω F, y.R = V ∧ M.sp y = β) := by
  rcases w863214 (Ω := Ω) hV with rfl | ⟨y, rfl⟩
  · obtain ⟨y⟩ := @Infinite.nonempty _ (k.w482450.w807625 Ω F)
    exact ⟨M.sp y, fun a _ => ValuationSubring.mem_top a, .inl rfl⟩
  · exact ⟨M.sp y, fun a ha => (((w265582.rings L Ω F t hB X b S M pre).1 y).2.2.2 _ (.inl rfl) a ha).2,
      .inr ⟨y, rfl, rfl⟩⟩

theorem w039284 [w030724 Ω F] (k : w032377) (w265582 : w606030) {t : Ω} (hB : v696127 L t) {X : Frame Ω F} {b : w267866 L t}
    {S : w753444 L} {M : w289150 Ω F S} (pre : w690427 b.1 M) {n : ℕ} {G : S.w931005 → F} (hG : w076709 M G)
    (w574403 : w157548 M G = n • X.K) {V : ValuationSubring F} {β : S.w931005}
    (hc : V = ⊤ ∨ ∃ y : w877358 Ω F, y.R = V ∧ M.sp y = β) :
    V.valuation (G β) = V.valuation ((M.gen X β)⁻¹ ^ n) := by
  obtain ⟨hK, w243701, -⟩ := (w265582.w906912 L Ω F t hB X b S M pre).1
  have hg0 : M.gen X β ≠ 0 := by simpa using hK.ne β
  have w713276 : (M.gen X β)⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero hg0)
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact le_antisymm ((v759039 _ w713276).2 (ValuationSubring.mem_top _)) ((v759039 _ (hG.ne _)).2 (ValuationSubring.mem_top _))
  · have w462571 := ((w265582.mul L Ω F t hB X b S M pre).2 _ hK).1 (n : ℤ)
    have h1 := (w265582.one L Ω F t hB X b S M pre G hG).1 y (M.sp y) (.inl rfl)
    have h2 := (w265582.one L Ω F t hB X b S M pre _ w462571.1).1 y (M.sp y) (.inl rfl)
    rw [w574403] at h1
    rw [w462571.2.1, w243701] at h2
    have e : y.v121985 (G (M.sp y)) = y.v121985 ((M.gen X (M.sp y))⁻¹ ^ n) := by
      simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at h1 h2
      linarith
    exact le_antisymm ((w530153 k.w482450 y w713276).2 (.inr e.ge)) ((w530153 k.w482450 y (hG.ne _)).2 (.inr e.le))

theorem w773540 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S} {P : Finset S.w931005}
    (hP : w740853 X b M P) {V : ValuationSubring F} {β : S.w931005} (hO : ∀ a ∈ M.v129527 β, a ∈ V) (β' : S.w931005)
    (hβ' : β' = β ∨ β' = S.w224517 β) : w351761 M P β' ∈ V := by
  unfold w351761
  split_ifs
  · apply hO
    rcases hβ' with rfl | rfl
    · exact (hP.model.par _).1
    · rw [← w873980]; exact (hP.model.par _).1
  · exact V.one_mem

theorem w744213 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S} {P : Finset S.w931005}
    (hP : w740853 X b M P) {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {β : S.w931005}
    (hO : ∀ a ∈ M.v129527 β, a ∈ V) : V.valuation (w351761 M P β) = 1 := by
  unfold w351761
  split_ifs with h
  · have hn : β ∈ S.v259673 := by
      rcases h with h | h
      · exact hP.sub h
      · exact w093545.1 (hP.sub h)
    obtain ⟨c, hc, -, e⟩ := (hP.model.par β).2.2 hn
    have h1 : V.valuation (M.par β) ≤ 1 := (V.valuation_le_one_iff _).2 (hO _ (hP.model.par β).1)
    have h2 : V.valuation (M.par (S.w224517 β)) ≤ 1 :=
      (V.valuation_le_one_iff _).2 (hO _ (by rw [← w873980]; exact (hP.model.par _).1))
    refine le_antisymm h1 ?_
    calc (1 : V.ValueGroup) = V.valuation (M.par β * M.par (S.w224517 β)) := by rw [e, w154774 hV hc]
      _ ≤ V.valuation (M.par β) := by rw [map_mul]; exact mul_le_of_le_one_right' h2
  · exact map_one _

theorem w078416 [w030724 Ω F] (k : w032377) {t : Ω} (hB : v696127 L t) {X : Frame Ω F} {b : w267866 L t} {S : w753444 L}
    {M : w289150 Ω F S} (pre : w690427 b.1 M) (V : ValuationSubring F) (β : S.w931005) :
    V.valuation (M.gen X (S.w224517 β)) = V.valuation (M.gen X β) := by
  by_cases hn : β ∈ S.v259673
  · rw [(k.model.w140320 L Ω F t hB X b S M pre β hn).1, Valuation.map_neg]
  · rw [w842525, not_not] at hn
    rw [hn]

theorem w323018 [w030724 Ω F] (k : w032377) (w265582 : w606030) {t : Ω} (hB : v696127 L t) {E : Ext Ω F ρ r} {b : w267866 L t}
    {S : w753444 L} {M : w289150 Ω F S} {P : Finset S.w931005} (hP : w740853 E.X b.1 M P) {io : S.w931005 → Fin ρ}
    {f : Fin ρ → F} {lam : S.w931005 → Fin ρ → F} (hF : v249888 E M P io f lam) {V : ValuationSubring F} {β : S.w931005}
    (hc : V = ⊤ ∨ ∃ y : w877358 Ω F, y.R = V ∧ M.sp y = β) (β' : S.w931005) (hβ' : β' = β ∨ β' = S.w224517 β)
    (j : Fin ρ) : w351761 M P β' / M.gen E.X β' * (lam β' j - E.v674267 V j) ∈ V := by
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact ValuationSubring.mem_top _
  · have hO : M.Over y β' := by
      rcases hβ' with rfl | rfl
      · exact .inl rfl
      · exact .inr (S.w460929 _).symm
    have h1 : (E.v674267 y.R j - lam β' j) / M.gen E.X β' ∈ y.R := (k.w482450.w130204 Ω F y _).2 (hF.reg β' y hO j)
    have h2 : w351761 M P β' ∈ y.R := by
      unfold w351761
      split_ifs
      · exact (((w265582.rings L Ω F t hB E.X b S M hP.model.pre).1 y).2.2.2 β' hO _ (hP.model.par β').1).2
      · exact y.R.one_mem
    have e : w351761 M P β' / M.gen E.X β' * (lam β' j - E.v674267 y.R j) =
        w351761 M P β' * -((E.v674267 y.R j - lam β' j) / M.gen E.X β') := by ring
    rw [e]
    exact mul_mem h2 (neg_mem h1)

theorem v620471 [w030724 Ω F] (k : w032377) (w265582 : w606030) (w914480 : w270327) {t : Ω} (hB : v696127 L t) (hg : 2 ≤ w236986 Ω F)
    {E : Ext Ω F ρ r} (hcan : w714403 L t E.X E.l E.k) {b : w267866 L t} {S : w753444 L} {M : w289150 Ω F S}
    {P : Finset S.w931005} (hP : w740853 E.X b.1 M P) {io : S.w931005 → Fin ρ} {f : Fin ρ → F} {lam : S.w931005 → Fin ρ → F}
    {n : ℕ} {G : S.w931005 → F} {τ : Ω} {d : Finset (w702225 Ω F ρ)} (hF : v249888 E M P io f lam)
    (hG : w524132 E.X M n G) (w955620 : w997197 E.X M P τ lam G d) : w668408 E n d := by
  have pre := hP.model.pre
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, -⟩ : ∃ i ∈ d, i.e = 0 := by
      have : (0 : Fin ρ → Ω) ∈ (w410163 d : Set (Fin ρ → Ω)) := by rw [w955620.w739279.2]; exact Set.mem_insert _ _
      simpa [w410163] using this
    exact ⟨i, hi, by rw [w955620.w739279.1 i hi]; exact one_ne_zero⟩
  · rw [eq_top_iff, w955620.w739279.2, ← (Pi.basisFun Ω (Fin ρ)).span_eq]
    refine Submodule.span_mono (Set.range_subset_iff.2 fun j => Set.mem_insert_of_mem _ ⟨j, ?_⟩)
    simp
  obtain ⟨β, hO, hc⟩ := w499480 (X := E.X) k w265582 hB pre V hV
  have w905690 : w592866 d V = V.valuation (G β) := w955620.size β V hO
  have w144612 := w914480 L Ω F t hB hg E.X E.l E.k hcan b S M P hP β V hO
  rw [max_eq_left ((V.valuation_le_one_iff _).2 (hV t)), one_pow] at w144612
  have hl : E.l.sup V.valuation = V.valuation (M.gen E.X β)⁻¹ ^ 3 := by
    rw [map_inv₀, inv_pow]
    exact eq_inv_of_mul_eq_one_left w144612
  have w405861 : V.valuation (G β) = V.valuation (M.gen E.X β)⁻¹ ^ n := by
    rw [← map_pow]; exact w039284 k w265582 hB pre hG.w083519 hG.w574403 hc
  have w477261 := w955620.span β V hO
  have w119982 : ∀ i ∈ d, i.g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {w991681 E.X M P lam β, w991681 E.X M P lam (S.w224517 β)})) := fun i hi => by
    rw [← w477261]
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have hx1 := w744213 hP hV hO
  have hxo : V.valuation (w351761 M P (S.w224517 β)) ≤ 1 := (V.valuation_le_one_iff _).2 (w773540 hP hO _ (.inr rfl))
  have w815993 := w078416 (X := E.X) k hB pre V β
  have hsg : v458770 d V = V.valuation (G β) * V.valuation (M.gen E.X β)⁻¹ := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      refine v011502 (LinearMap.snd F _ F) _ ?_ (w119982 i hi)
      rintro _ ⟨g, hg', rfl⟩
      rcases hg' with ⟨j, rfl⟩ | hg'
      · simp
      · rcases hg' with rfl | rfl
        · simp [w991681, hx1]
        · simp only [w991681, LinearMap.snd_apply, Prod.smul_snd, smul_eq_mul, mul_one, map_mul, map_div₀, map_inv₀]
          rw [w815993, div_eq_mul_inv]
          exact mul_le_mul' le_rfl (mul_le_of_le_one_left' hxo)
    · have hu : G β • w991681 E.X M P lam β ∈ w502884 (w648733 d) V := by
        rw [w477261]; exact Submodule.subset_span ⟨_, Or.inr (Set.mem_insert _ _), rfl⟩
      have := v011502 (LinearMap.snd F _ F) (v458770 d V) ?_ hu
      · simpa [w991681, hx1] using this
      · intro g hg
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
        exact Finset.le_sup (f := fun i => V.valuation i.g.2) hi
  refine ⟨?_, ?_, ?_⟩
  · rw [w905690, w405861, hl, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · rw [hsg, w405861, hl, ← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · intro i hi j
    rw [w905690]
    let φ : w467740 F ρ →ₗ[F] F := (LinearMap.proj (R := F) (φ := fun _ : Fin ρ => F) j).comp (LinearMap.fst F _ F) - E.v674267 V j • LinearMap.snd F _ F
    have hφ : ∀ g : w467740 F ρ, φ g = g.1 j - g.2 * E.v674267 V j := fun g => by simp [φ, mul_comm]
    rw [← hφ]
    refine v011502 φ _ ?_ (w119982 i hi)
    rintro _ ⟨g, hg', rfl⟩
    rw [hφ]
    rcases hg' with ⟨j', rfl⟩ | hg'
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul, sub_zero, map_mul]
      refine mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 ?_)
      rw [Pi.single_apply]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    · have key : ∀ β', (β' = β ∨ β' = S.w224517 β) → V.valuation ((G β • w991681 E.X M P lam β').1 j -
          (G β • w991681 E.X M P lam β').2 * E.v674267 V j) ≤ V.valuation (G β) := fun β' hβ' => by
        have e : (G β • w991681 E.X M P lam β').1 j - (G β • w991681 E.X M P lam β').2 * E.v674267 V j =
            G β * (w351761 M P β' / M.gen E.X β' * (lam β' j - E.v674267 V j)) := by
          simp only [w991681, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (w323018 k w265582 hB hP hF hc β' hβ' j))
      rcases hg' with rfl | rfl
      · exact key _ (.inl rfl)
      · exact key _ (.inr rfl)

end w999830

theorem w494427 : w601893 := by
  intro k w265582 w914480 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hL w955620
  exact w999830.v620471 k w265582 w914480 hB hg hE.can hP hF hG w955620

end w439130.w893729.v024315
