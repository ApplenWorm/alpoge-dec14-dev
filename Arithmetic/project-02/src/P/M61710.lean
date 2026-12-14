import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w681981

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
  {S : w753444 L} {M : w289150 Ω F S}

theorem w113004 (x : w877358 Ω F) (β : S.w931005) : M.Over x (S.w224517 β) ↔ M.Over x β := by
  unfold w289150.Over
  rw [S.w460929]
  exact or_comm

theorem w873980 (β : S.w931005) : M.v129527 (S.w224517 β) = M.v129527 β := by
  ext a
  simp only [w289150.v129527, Set.mem_ofPred_eq, w113004, S.w460929]
  tauto

theorem w683356 (k : w032377) (i : S.ι) : Nonempty (w877358 L (S.K i)) := by
  have := k.w482450.w807625 L (S.K i)
  infer_instance

theorem w314426 {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1) (h2 : w a⁻¹ ≤ 1) :
    w a = 1 := by
  rw [map_inv₀] at h2
  have w713276 : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ w713276).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem w644288 (k : w032377) {β : S.w931005} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.v129527 β) (h2 : a⁻¹ ∈ M.v129527 β)
    (x : w877358 Ω F) (hx : M.Over x β) : x.v121985 a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.w428718 ha] at e1
  rw [x.w428718 (inv_ne_zero ha), x.w926864 k.w482450.w633397 ha] at e2
  omega

theorem w282159 {G : S.w931005 → F} (hG : w076709 M G) (β : S.w931005) :
    G (S.w224517 β) / G β ≠ 0 ∧ G (S.w224517 β) / G β ∈ M.v129527 β ∧ (G (S.w224517 β) / G β)⁻¹ ∈ M.v129527 β ∧
      G (S.w224517 β) = G β * (G (S.w224517 β) / G β) := by
  refine ⟨div_ne_zero (hG.ne _) (hG.ne _), hG.w224517 β, ?_, (mul_div_cancel₀ _ (hG.ne β)).symm⟩
  have h := hG.w224517 (S.w224517 β)
  rw [S.w460929, w873980] at h
  rwa [inv_div]

theorem w012879 (k : w032377) {G : S.w931005 → F} (hG : w076709 M G) {x : w877358 Ω F} {β : S.w931005}
    (hx : M.Over x β) : x.v121985 (G (M.sp x)) = x.v121985 (G β) := by
  rcases hx with h | h
  · rw [h]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := w282159 hG β
    rw [h, hu, k.w482450.w633397 Ω F x _ _ (hG.ne β) hu0,
      w644288 k hu0 hu1 hu2 x (Or.inr h), add_zero]

theorem w758827 {G : S.w931005 → F} (hG : w076709 M G) (x : w877358 Ω F) :
    w157548 M G x = -x.v121985 (G (M.sp x)) := by
  unfold w157548
  rw [v211053.w436091]
  exact hG.fin.subset fun y hy => by simpa using hy

theorem w020956 {G : S.w931005 → F} (hG : w076709 M G) (i : S.ι) (P : w877358 L (S.K i)) :
    w422934 M G i = M.v i (G ⟨i, P⟩) := by
  have h : (fun P' => M.v i (G ⟨i, P'⟩)) = fun _ => M.v i (G ⟨i, P⟩) :=
    funext fun P' => hG.size i P' P
  have : Nonempty (w877358 L (S.K i)) := ⟨P⟩
  show iSup _ = _
  rw [h, ciSup_const]

theorem w435150 {G : S.w931005 → F} (hG : w076709 M G) (β : S.w931005) : w422934 M G β.1 = M.v β.1 (G β) :=
  w020956 hG β.1 β.2

theorem w375412 {G : S.w931005 → F} (hG : w076709 M G) (β : S.w931005) :
    w422934 M G (S.w224517 β).1 = M.v (S.w224517 β).1 (G β) := by
  obtain ⟨hu0, hu1, hu2, hu⟩ := w282159 hG β
  rw [w435150 hG (S.w224517 β), hu, map_mul, w314426 hu0 hu1.2.2 hu2.2.2, mul_one]

theorem w892587 (k : w032377) {G : S.w931005 → F} (hG : w076709 M G) (i : S.ι) : w422934 M G i ≠ 0 := by
  obtain ⟨P⟩ := w683356 k (S := S) i
  rw [w020956 hG i P]
  exact (Valuation.ne_zero_iff _).mpr (hG.ne _)

theorem w542096 (k : w032377) {t : Ω} (ht : v696127 L t) {b : w267866 L t} (hM : w690427 b.1 M)
    {G : S.w931005 → F} (hG : w076709 M G) {β : S.w931005} (hβ : β ∉ S.v259673)
    (hs : ∀ x : w877358 Ω F, x.v121985 (G (M.sp x)) ≠ 0 → M.sp x ≠ β) : M.v276258 Ω β (G β) = 0 := by
  have h := k.v739766 ht hM β (hG.ne β)
  rw [if_neg hβ, add_zero] at h
  rw [← h]
  have w339905 : S.w224517 β = β := by
    by_contra w713276
    exact hβ (by simp [w753444.v259673, w713276])
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [finsum_eq_if]
  split_ifs with hx
  swap
  · rfl
  have hx' : M.sp x = β := by
    rcases hx with h' | h'
    · exact h'
    · rwa [w339905] at h'
  by_contra w713276
  exact hs x (by rwa [hx']) hx'

theorem w291508 {T : Set S.w931005} (hT : T.Finite) (i : S.ι) :
    {P : w877358 L (S.K i) | (⟨i, P⟩ : S.w931005) ∈ T}.Finite :=
  Set.Finite.of_finite_image (f := fun P => (⟨i, P⟩ : S.w931005))
    (hT.subset (by rintro _ ⟨P, hP, rfl⟩; exact hP)) (fun P _ Q _ h => by simpa using h)

theorem w044151 (k : w032377) {t : Ω} (ht : v696127 L t) {b : w267866 L t} (hM : w690427 b.1 M)
    {G : S.w931005 → F} (hG : w076709 M G) (i : S.ι) (P : w877358 L (S.K i)) :
    w203214 M G i P = -M.v276258 Ω ⟨i, P⟩ (G ⟨i, P⟩) := by
  unfold w203214
  rw [v211053.w436091]
  refine ((w291508 S.v259673.finite_toSet i).union (w291508 (hG.fin.image M.sp) i)).subset
    fun Q hQ => ?_
  simp only [Function.mem_support, ne_eq, neg_eq_zero] at hQ
  by_contra hno
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq,
    not_or, not_exists, not_and] at hno
  exact hQ (w542096 k ht hM hG hno.1 fun x hx w217862 => hno.2 x hx w217862)

theorem w304826 (k : w032377) {t : Ω} (ht : v696127 L t) {b : w267866 L t} (hM : w690427 b.1 M)
    {G : S.w931005 → F} (hG : w076709 M G) (β : S.w931005) : w203214 M G β.1 β.2 = -M.v276258 Ω β (G β) :=
  w044151 k ht hM hG β.1 β.2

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

theorem w353865 (k : w032377) {G : S.w931005 → F} (hG : w076709 M G) (φ : F) :
    φ ∈ w210261 M G ↔ φ ∈ w169090 Ω (w157548 M G) ∧ w901410 M G φ ≤ 1 := by
  have hn : w901410 M G φ ≤ 1 ↔ ∀ i, M.v i φ ≤ w422934 M G i := by
    unfold w901410
    rw [Finset.sup_le_iff]
    simp only [Finset.mem_univ, true_imp_iff]
    exact forall_congr' fun i => div_le_one₀ (pos_iff_ne_zero.mpr (w892587 k hG i))
  have hq : ∀ (i : S.ι) (g : F), g ≠ 0 → (M.v i (φ / g) ≤ 1 ↔ M.v i φ ≤ M.v i g) :=
    fun i g hg => by
      rw [map_div₀]
      exact div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hg))
  have ho : ∀ (x : w877358 Ω F) (g : F), g ≠ 0 → (x.v494659 0 (φ / g) ↔ x.v494659 (x.v121985 g) φ) :=
    fun x g hg => by
      by_cases h0 : φ = 0
      · subst h0
        simp [w877358.v494659]
      · rw [x.w428718 (div_ne_zero h0 hg), x.w428718 h0, x.w620740 k.w482450.w633397 h0 hg]
        omega
  rw [k.w482450.w335429 Ω F, hn]
  constructor
  · intro h
    refine ⟨fun x => ?_, fun i => ?_⟩
    · rw [w758827 hG, neg_neg]
      exact (ho x _ (hG.ne _)).mp ((h (M.sp x)).1 x (Or.inl rfl))
    · obtain ⟨P⟩ := w683356 k (S := S) i
      rw [w020956 hG i P]
      exact (hq i _ (hG.ne _)).mp (h ⟨i, P⟩).2.1
  · rintro ⟨h1, h2⟩ β
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · have h3 := h1 x
      rw [w758827 hG, neg_neg, w012879 k hG hx] at h3
      exact (ho x _ (hG.ne _)).mpr h3
    · exact (hq _ _ (hG.ne _)).mpr (w435150 hG β ▸ h2 β.1)
    · exact (hq _ _ (hG.ne _)).mpr (w375412 hG β ▸ h2 (S.w224517 β).1)

theorem w502884 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} (k : w032377) (hMod : w887255 X b M)
    {G : S.w931005 → F} (hG : w076709 M G) (W : Submodule Ω F) (hW : Module.Finite Ω W) :
    v885827 b (w901410 M G) W := by
  have hc : ∀ i, ∃ c : Ω, w422934 M G i = b c := fun i => by
    obtain ⟨P⟩ := w683356 k (S := S) i
    rw [w020956 hG i P]
    exact hMod.group i _
  choose c hc using hc
  have hc0 : ∀ i, c i ≠ 0 := fun i h => w892587 k hG i (by rw [hc i, h, map_zero])
  let s : S.ι → F := fun i => algebraMap Ω F (c i)⁻¹
  have hs : s ≠ 0 := fun h => by
    have h3 := congrFun h S.pos.some
    simp [s, hc0] at h3
  convert hMod.dim s W hs hW using 1
  funext q
  unfold w901410
  congr 1
  funext i
  simp only [s, map_mul, hMod.ext, map_inv₀, hc i, div_eq_mul_inv]

end w681981

theorem w681981 : w995391 := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  have hV := k.v508934 ht hM
  refine ⟨fun x β hx => ?_, fun β => ?_, fun i => w681981.w892587 k hG i,
    fun φ => w681981.w353865 k hG φ, fun c φ => ?_,
    fun W hW => w681981.w502884 k (k.v034729 ht X hM) hG W hW⟩
  · rw [w681981.w758827 hG, w681981.w012879 k hG hx]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := w681981.w282159 hG β
    refine ⟨w681981.w304826 k ht hM hG β, ?_, w681981.w435150 hG β, w681981.w375412 hG β⟩
    have w826580 : G (S.w224517 β) / G β ∈ M.v129527 (S.w224517 β) := by rw [w681981.w873980]; exact hu1
    have w469982 : (G (S.w224517 β) / G β)⁻¹ ∈ M.v129527 (S.w224517 β) := by rw [w681981.w873980]; exact hu2
    rw [w681981.w304826 k ht hM hG (S.w224517 β), hu, hV.w681958 _ _ _ (hG.ne β) hu0,
      w681981.w299717 k ht X hM hR hu0 w826580 w469982, add_zero]
  · unfold w901410
    rw [NNReal.mul_finset_sup]
    congr 1
    funext i
    rw [hV.smul, mul_div_assoc]

end w439130.w893729.v084879
