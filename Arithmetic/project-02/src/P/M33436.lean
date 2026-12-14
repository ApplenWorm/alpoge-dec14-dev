import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w310219

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
  {S : w753444 L} {M : w289150 Ω F S}

theorem w683356 (k : w032377) (i : S.ι) : Nonempty (w877358 L (S.K i)) := by
  have := k.w482450.w807625 L (S.K i)
  infer_instance

theorem w314426 {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1)
    (h2 : w a⁻¹ ≤ 1) : w a = 1 := by
  rw [map_inv₀] at h2
  have w713276 : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ w713276).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem w644288 (k : w032377) {β : S.w931005} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.v129527 β)
    (h2 : a⁻¹ ∈ M.v129527 β) (x : w877358 Ω F) (hx : M.Over x β) : x.v121985 a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.w428718 ha] at e1
  rw [x.w428718 (inv_ne_zero ha), x.w926864 k.w482450.w633397 ha] at e2
  omega

theorem v681293 (k : w032377) {β : S.w931005} {a a' : F} (ha : a ∈ M.v129527 β) (ha' : a' ∈ M.v129527 β) :
    a * a' ∈ M.v129527 β :=
  (M.ring k.w482450 β).mul_mem ha ha'

theorem w906244 {G : S.w931005 → F} (hG : w076709 M G) (β : S.w931005) :
    G β / G (S.w224517 β) ∈ M.v129527 β := by
  have h := hG.w224517 (S.w224517 β)
  rwa [S.w460929, M.w873980] at h

theorem v810703 (k : w032377) {β : S.w931005} {a : F} (h1 : a ∈ M.v129527 β) (h2 : a⁻¹ ∈ M.v129527 β)
    (n : ℤ) : a ^ n ∈ M.v129527 β := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact M.w686996 k.w482450 β h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact M.w686996 k.w482450 β h2 m

theorem w299717 (k : w032377) {t : Ω} (ht : v696127 L t) {b : w267866 L t} (X : Frame Ω F)
    (hM : w690427 b.1 M) (hR : w062003) {γ : S.w931005} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.v129527 γ)
    (h2 : a⁻¹ ∈ M.v129527 γ) : M.v276258 Ω γ a = 0 := by
  have hV := k.v508934 ht hM
  have w573381 : M.v γ.1 a = 1 := w314426 ha h1.2.1 h2.2.1
  have hr := (hR L Ω F t ht X b S M hM).2 γ
  have g1 := ((hr.1 a).mp (hr.2.2.2 a h1).1).2
  have g2 := ((hr.1 a⁻¹).mp (hr.2.2.2 a⁻¹ h2).1).2
  have w418967 : M.red γ.1 a ≠ 0 := fun h0 => by
    have h3 := (hM.w156057 γ.1 a h1.2.1).mp h0
    rw [w573381] at h3
    exact lt_irrefl _ h3
  rw [hV.inv γ.1 a w573381] at g2
  rw [hV.w697669 γ a 1 (by rw [one_smul]; exact w573381), one_smul]
  rw [γ.2.w428718 w418967] at g1
  rw [γ.2.w428718 (inv_ne_zero w418967), γ.2.w926864 k.w482450.w633397 w418967] at g2
  omega

theorem w296950 (k : w032377) {t : Ω} (ht : v696127 L t) {b : w267866 L t} (hM : w690427 b.1 M)
    (β : S.w931005) {a : F} (ha : a ≠ 0) (n : ℤ) : M.v276258 Ω β (a ^ n) = n * M.v276258 Ω β a := by
  have hV := k.v508934 ht hM
  have h1 : M.v276258 Ω β (1 : F) = 0 := by simpa using hV.w461952 β 1 one_ne_zero
  have w462571 : ∀ m : ℕ, M.v276258 Ω β (a ^ m) = m * M.v276258 Ω β a := by
    intro m
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hV.w681958 β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, w462571]
  · have h := hV.w681958 β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, w462571] at h
    rw [zpow_neg, zpow_natCast]
    linarith

end w310219

theorem w310219 : w081163 := by
  intro k hR hO L Ω F _ _ _ _ _ _ t ht X b S M hM
  have hV := k.v508934 ht hM
  have hC := k.w482450
  have hd : ∀ G, w076709 M G → ∀ x, w157548 M G x = -x.v121985 (G (M.sp x)) := fun G hG x =>
    (hO L Ω F t ht X b S M hM G hG).1 x _ (M.w827493 x)
  have w573381 : ∀ G, w076709 M G → ∀ i (P : w877358 L (S.K i)),
      w203214 M G i P = -M.v276258 Ω ⟨i, P⟩ (G ⟨i, P⟩) := fun G hG i P =>
    ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).1
  have hs : ∀ G, w076709 M G → ∀ i (P : w877358 L (S.K i)), w422934 M G i = M.v i (G ⟨i, P⟩) :=
    fun G hG i P => ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).2.2.1
  refine ⟨fun f hf => ?_, fun G hG => ⟨fun n => ?_, fun G' hG' => ?_, fun G' hu => ?_⟩⟩
  · have hG : w076709 M (fun _ => f) := by
      refine ⟨fun _ => hf, fun β => ?_, fun _ _ _ => rfl, hC.w907986 Ω F f hf⟩
      show f / f ∈ M.v129527 β
      rw [div_self hf]
      exact (M.ring hC β).one_mem
    refine ⟨hG, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ hG x, Finsupp.neg_apply, v432712 hC.w907986 hf]
    · have hc : M.v i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) = 1 :=
        Classical.epsilon_spec (hV.scale i f hf)
      have hg : M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) ≠ 0 :=
        fun h0 => by
          have h3 := (hM.w156057 i _ hc.le).mp h0
          rw [hc] at h3
          exact lt_irrefl _ h3
      have e : w203214 M (fun _ => f) i =
          -v964276 L (M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f)) := by
        ext P
        rw [w573381 _ hG i P, Finsupp.neg_apply, v432712 hC.w907986 hg]
        rfl
      unfold w246623
      rw [e, v211053.w354840, hC.w962636 L (S.K i) _ hg, neg_zero]
  · have w875819 : w076709 M (G ^ n) := by
      refine ⟨fun β => ?_, fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G β ^ n ≠ 0
        exact zpow_ne_zero n (hG.ne β)
      · show G (S.w224517 β) ^ n / G β ^ n ∈ M.v129527 β
        rw [← div_zpow]
        exact w310219.v810703 k (hG.w224517 β) (by rw [inv_div]; exact w310219.w906244 hG β) n
      · show M.v i (G ⟨i, P⟩ ^ n) = M.v i (G ⟨i, P'⟩ ^ n)
        rw [map_zpow₀, map_zpow₀, hG.size i P P']
      · refine hG.fin.subset fun x hx => ?_
        show x.v121985 (G (M.sp x)) ≠ 0
        intro h0
        apply hx
        show x.v121985 (G (M.sp x) ^ n) = 0
        rw [x.w674486 hC.w633397 (hG.ne _), h0, mul_zero]
    refine ⟨w875819, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ w875819, Finsupp.smul_apply, hd _ hG, smul_eq_mul]
      show -x.v121985 (G (M.sp x) ^ n) = _
      rw [x.w674486 hC.w633397 (hG.ne _)]
      ring
    · obtain ⟨P⟩ := w310219.w683356 k i
      have e : w203214 M (G ^ n) i = n • w203214 M G i := by
        ext Q
        rw [w573381 _ w875819, Finsupp.smul_apply, w573381 _ hG, smul_eq_mul]
        show -M.v276258 Ω ⟨i, Q⟩ (G ⟨i, Q⟩ ^ n) = _
        rw [w310219.w296950 k ht hM _ (hG.ne _)]
        ring
      refine ⟨e, by unfold w246623; rw [e, v211053.w276862], ?_⟩
      rw [hs _ w875819 i P, hs _ hG i P]
      exact map_zpow₀ _ _ _
  · have w633919 : w076709 M (G * G') := by
      refine ⟨fun β => mul_ne_zero (hG.ne β) (hG'.ne β), fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G (S.w224517 β) * G' (S.w224517 β) / (G β * G' β) ∈ M.v129527 β
        rw [mul_div_mul_comm]
        exact w310219.v681293 k (hG.w224517 β) (hG'.w224517 β)
      · show M.v i (G ⟨i, P⟩ * G' ⟨i, P⟩) = M.v i (G ⟨i, P'⟩ * G' ⟨i, P'⟩)
        rw [map_mul, map_mul, hG.size i P P', hG'.size i P P']
      · refine (hG.fin.union hG'.fin).subset fun x hx => ?_
        rw [Set.mem_union]
        by_cases h1 : x.v121985 (G (M.sp x)) = 0
        · refine Or.inr fun h2 => hx ?_
          show x.v121985 (G (M.sp x) * G' (M.sp x)) = 0
          rw [hC.w633397 Ω F x _ _ (hG.ne _) (hG'.ne _), h1, h2, add_zero]
        · exact Or.inl h1
    refine ⟨w633919, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ w633919, Finsupp.add_apply, hd _ hG, hd _ hG']
      show -x.v121985 (G (M.sp x) * G' (M.sp x)) = _
      rw [hC.w633397 Ω F x _ _ (hG.ne _) (hG'.ne _)]
      ring
    · obtain ⟨P⟩ := w310219.w683356 k i
      have e : w203214 M (G * G') i = w203214 M G i + w203214 M G' i := by
        ext Q
        rw [w573381 _ w633919, Finsupp.add_apply, w573381 _ hG, w573381 _ hG']
        show -M.v276258 Ω ⟨i, Q⟩ (G ⟨i, Q⟩ * G' ⟨i, Q⟩) = _
        rw [hV.w681958 _ _ _ (hG.ne _) (hG'.ne _)]
        ring
      refine ⟨e, by unfold w246623; rw [e, v211053.w763942], ?_⟩
      rw [hs _ w633919 i P, hs _ hG i P, hs _ hG' i P]
      exact map_mul _ _ _
  · have hu0 : ∀ β, G' β / G β ≠ 0 := fun β => div_ne_zero (hu β).1 (hG.ne β)
    have hu1 : ∀ β, (G' β / G β)⁻¹ ∈ M.v129527 β := fun β => by
      rw [inv_div]
      exact (hu β).2.2
    have hsplit : ∀ β, G' β = G β * (G' β / G β) := fun β =>
      (mul_div_cancel₀ _ (hG.ne β)).symm
    have hvu : ∀ β, M.v β.1 (G' β) = M.v β.1 (G β) := fun β => by
      rw [hsplit β, map_mul, w310219.w314426 (hu0 β) (hu β).2.1.2.1 (hu1 β).2.1, mul_one]
    have w472461 : ∀ x : w877358 Ω F, x.v121985 (G' (M.sp x)) = x.v121985 (G (M.sp x)) := fun x => by
      rw [hsplit (M.sp x), hC.w633397 Ω F x _ _ (hG.ne _) (hu0 _),
        w310219.w644288 k (hu0 _) (hu _).2.1 (hu1 _) x (M.w827493 x), add_zero]
    have w645383 : w076709 M G' := by
      refine ⟨fun β => (hu β).1, fun β => ?_, fun i P P' => ?_, ?_⟩
      · have h' : G' (S.w224517 β) / G (S.w224517 β) ∈ M.v129527 β := by
          have := (hu (S.w224517 β)).2.1
          rwa [M.w873980] at this
        have hb := hG.ne β
        have hb' := (hu β).1
        have ho := hG.ne (S.w224517 β)
        have e : G' (S.w224517 β) / G' β =
            G (S.w224517 β) / G β * (G' (S.w224517 β) / G (S.w224517 β)) * (G β / G' β) := by
          field_simp
        rw [e]
        exact w310219.v681293 k (w310219.v681293 k (hG.w224517 β) h') (hu β).2.2
      · exact (hvu ⟨i, P⟩).trans ((hG.size i P P').trans (hvu ⟨i, P'⟩).symm)
      · simp only [w472461]
        exact hG.fin
    refine ⟨w645383, ?_, ?_, ?_, ?_⟩
    · ext x
      rw [hd _ w645383, hd _ hG, w472461]
    · funext i
      ext P
      rw [w573381 _ w645383, w573381 _ hG, hsplit ⟨i, P⟩, hV.w681958 _ _ _ (hG.ne _) (hu0 _),
        w310219.w299717 k ht X hM hR (hu0 _) (hu _).2.1 (hu1 _), add_zero]
    · funext i
      obtain ⟨P⟩ := w310219.w683356 k i
      rw [hs _ w645383 i P, hs _ hG i P]
      exact hvu ⟨i, P⟩
    · ext φ
      show (∀ β, φ / G' β ∈ M.v129527 β) ↔ ∀ β, φ / G β ∈ M.v129527 β
      constructor
      · intro h β
        have e : φ / G β = φ / G' β * (G' β / G β) := (div_mul_div_cancel₀ (hu β).1).symm
        rw [e]
        exact w310219.v681293 k (h β) (hu β).2.1
      · intro h β
        have e : φ / G' β = φ / G β * (G β / G' β) := (div_mul_div_cancel₀ (hG.ne β)).symm
        rw [e]
        exact w310219.v681293 k (h β) (hu β).2.2

end w439130.w893729.v084879
