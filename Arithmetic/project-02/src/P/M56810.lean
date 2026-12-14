import P.M11548
import P.M51342
import P.M94757

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

theorem w024372 : w436139 := by
  intro w537204 _ w850081 L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP ρ η w477261 hind
  classical
  have := hB.char
  have h2 : b.1 (2 : Ω) = 1 := by
    have h := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at h
  have w739633 : (2 : Ω) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hfin : Module.Finite Ω (X.R 2 0) := by
    rw [← w477261]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range η)
  have w119982 := w419139.w502884 w537204 hB hM hP hfin
  have hρ : finrank Ω (X.R 2 0) = ρ := by
    rw [← w477261, finrank_span_eq_card hind, Fintype.card_fin]
  have hch : ∀ β : S.w931005, ∃ (c : Ω) (y y' : w877358 Ω F), M.Over y β ∧ M.Over y' β ∧ (β ∈ P → c ≠ 0 ∧ b.1 c < 1 ∧
      M.par β * M.par (S.w224517 β) = algebraMap Ω F c ∧ ∀ a ∈ M.v129527 β, ((∃ a' ∈ M.v129527 β, ∃ a'' ∈ M.v129527 β,
        a = M.par β * a' + M.par (S.w224517 β) * a'') ↔ b.1 (y.val a + y'.val a) ≤ b.1 c)) := by
    intro β
    by_cases hβ : β ∈ P
    · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 (hP.sub hβ)
      obtain ⟨y, y', -, hy, hy', -, hiff, -⟩ := w850081 L Ω F t hB X b S M hM.pre β (hP.sub hβ) c hc
      exact ⟨c, y, y', hy, hy', fun _ => ⟨hc0, hc1, hc, hiff⟩⟩
    · obtain ⟨x, hx⟩ := hM.w571671 β
      exact ⟨1, x, x, hx, hx, fun h => absurd h hβ⟩
  choose c y y' hy hy' w924030 using hch
  let mu : S.w931005 → F → Ω := fun β q => (y β).val (q * M.gen X β ^ 2) + (y' β).val (q * M.gen X β ^ 2)
  have w984771 : ∀ β {n : ℕ} (a : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ X.R 2 0) →
      mu β (∑ i, a i • q i) = ∑ i, a i * mu β (q i) := by
    intro β n a q hq
    simp only [mu]
    rw [w419139.v082918 w537204 hB hM (hy β) _ a q hq, w419139.v082918 w537204 hB hM (hy' β) _ a q hq,
      ← Finset.sum_add_distrib]
    simp only [mul_add]
  have w744151 : ∀ β (a : Ω) q, q ∈ X.R 2 0 → mu β (a • q) = a * mu β q := by
    intro β a q hq
    simpa using w984771 β (n := 1) (fun _ => a) (fun _ => q) fun _ => hq
  have w008274 : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q + q') = mu β q + mu β q' := by
    intro β q q' hq hq'
    have := w984771 β (n := 2) (fun _ => 1) ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two] using this
  have w375231 : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q - q') = mu β q - mu β q' := by
    intro β q q' hq hq'
    have := w984771 β (n := 2) ![1, -1] ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using this
  have w259756 : ∀ β q, q ∈ X.R 2 0 → b.1 (mu β q) ≤ w460837 X 2 b.1 q :=
    fun β q hq => w419139.v847862 w537204 hB hM w119982 hq (hy β) (hy' β)
  have hI : ∀ β ∈ P, ∀ q ∈ X.R 2 0, w460837 X 2 b.1 q ≤ 1 → ((∃ a' ∈ M.v129527 β, ∃ a'' ∈ M.v129527 β,
      q * M.gen X β ^ 2 = M.par β * a' + M.par (S.w224517 β) * a'') ↔ b.1 (mu β q) ≤ b.1 (c β)) :=
    fun β hβ q hq hn => (w924030 β hβ).2.2.2 _ (w419139.w228450 w537204 hB hM hq hn β)
  let en : Fin P.card ≃ P := P.equivFin.symm
  have w841737 : ∀ β ∈ P, ∃ m, (en m : S.w931005) = β := fun β hβ => ⟨en.symm ⟨β, hβ⟩, by simp⟩
  have w559697 : ∀ i : Fin P.card, ∃ φ : F, φ ∈ X.R 2 0 ∧ w460837 X 2 b.1 φ ≤ 1 ∧
      ∀ j, b.1 (mu (en j) φ - if j = i then 2 else 0) < 1 := by
    intro i
    obtain ⟨φ, hφ, hn, w573381⟩ := hP.free (en i) (en i).2
    refine ⟨φ, hφ, hn, fun j => ?_⟩
    have ha := w419139.w228450 w537204 hB hM hφ hn (en j)
    have e1 := (hM.value _ _ ha).2 _ (hy (en j))
    have e2 := (hM.value _ _ ha).2 _ (hy' (en j))
    have w789555 : ((en j : S.w931005) = en i) ↔ j = i := ⟨fun h => en.injective (Subtype.ext h), fun h => h ▸ rfl⟩
    rw [w573381 (en j) (en j).2] at e1 e2
    simp only [w789555] at e1 e2
    have e : mu (en j) φ - (if j = i then 2 else 0) =
        ((y (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) +
          ((y' (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) := by
      simp only [mu]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [e]
    exact b.1.map_add_lt e1 e2
  choose φ w078812 w487160 w103759 using w559697
  let G : Matrix (Fin P.card) (Fin P.card) Ω := fun i j => (2 : Ω)⁻¹ * mu (en j) (φ i)
  have hG : ∀ i j, b.1 (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j) < 1 := by
    intro i j
    have e : G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j =
        (2 : Ω)⁻¹ * (mu (en j) (φ i) - if j = i then 2 else 0) := by
      rw [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [G, ↓reduceIte]
        rw [mul_sub, inv_mul_cancel₀ w739633]
      · simp only [G, hij, Ne.symm hij, ↓reduceIte, sub_zero]
    rw [e, map_mul, map_inv₀, h2, inv_one, one_mul]
    exact w103759 i j
  have w912953 : ∀ i j, b.1 (G i j) ≤ 1 := fun i j => by
    have := b.1.map_add (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
      ((1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hG i j).le (w419139.w438375 b.1 i j))
  have w557112 := w419139.w665559 b.1 G hG
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 fun h => by rw [h, map_zero] at w557112; exact zero_ne_one w557112
  have hinv := w419139.v378208 b.1 G w912953 w557112
  let E : Fin P.card → F := fun i => ∑ j, G⁻¹ i j • φ j
  have w120792 : ∀ i, E i ∈ X.R 2 0 := fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (w078812 j)
  have w052936 : ∀ i, w460837 X 2 b.1 (E i) ≤ 1 := fun i => by
    refine (w419139.v812981 b.1 w119982 _ _ fun j => Submodule.smul_mem _ _ (w078812 j)).trans
      (Finset.sup_le fun j _ => ?_)
    rw [w419139.v042732 b.1 w119982 _ (w078812 j)]
    exact (mul_le_of_le_one_left zero_le (hinv i j)).trans (w487160 j)
  have w409881 : ∀ i m, mu (en m) (E i) = if i = m then 2 else 0 := by
    intro i m
    rw [w984771 _ _ _ w078812]
    have e : ∀ j, G⁻¹ i j * mu (en m) (φ j) = 2 * (G⁻¹ i j * G j m) := fun j => by
      simp only [G]
      field_simp
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.nonsing_inv_mul G hunit,
      Matrix.one_apply]
    split_ifs <;> simp
  let W' : Submodule Ω F :=
    { carrier := {q | q ∈ X.R 2 0 ∧ ∀ β ∈ P, mu β q = 0}
      add_mem' := fun {q q'} hq hq' => ⟨Submodule.add_mem _ hq.1 hq'.1, fun β hβ => by
        rw [w008274 β q q' hq.1 hq'.1, hq.2 β hβ, hq'.2 β hβ, add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, fun β _ => by
        simpa using w744151 β 0 0 (Submodule.zero_mem _)⟩
      smul_mem' := fun a q hq => ⟨Submodule.smul_mem _ _ hq.1, fun β hβ => by
        rw [w744151 β a q hq.1, hq.2 β hβ, mul_zero]⟩ }
  have w404037 : W' ≤ X.R 2 0 := fun q hq => hq.1
  obtain ⟨r, s, e, e', w671154, -, w041700⟩ :=
    (w537204.w246212.norm Ω F F b.1).sub (w460837 X 2 b.1) (X.R 2 0) W' w119982 w404037
  have he := w419139.w478677 b.1 w041700
  have w706962 : ∀ l, e l ∈ W' := fun l => w671154 ▸ Submodule.subset_span ⟨l, rfl⟩
  let h : Fin (P.card + r) → F := Fin.append E e
  have w180800 : ∀ i, h i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [h] using w120792 i
    | right l => simpa [h] using (w706962 l).1
  have w721131 : ∀ (a : Fin (P.card + r) → Ω) m, mu (en m) (∑ i, a i • h i) = 2 * a (Fin.castAdd r m) := by
    intro a m
    rw [w984771 _ _ _ w180800, Fin.sum_univ_add]
    simp only [h, Fin.append_left, Fin.append_right, w409881, (w706962 _).2 _ (en m).2, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
    simp [mul_comm]
  have w551590 : w430315 b.1 (w460837 X 2 b.1) h := by
    refine w419139.w283365 b.1 w119982 h w180800 (fun i => ?_) (fun a i => ?_)
    · induction i using Fin.addCases with
      | left i => simpa [h] using w052936 i
      | right l => simp [h, he.apply l]
    · have w573381 : ∑ j, a j • h j ∈ X.R 2 0 := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (w180800 j)
      have hleft : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ w460837 X 2 b.1 (∑ j, a j • h j) := fun m => by
        have := w259756 (en m) _ w573381
        rwa [w721131, map_mul, h2, one_mul] at this
      induction i using Fin.addCases with
      | left m => exact hleft m
      | right l =>
        have w745764 : ∑ m, a (Fin.castAdd r m) • E m ∈ X.R 2 0 :=
          Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (w120792 m)
        have w681963 : ∑ l, a (Fin.natAdd P.card l) • e l = ∑ j, a j • h j - ∑ m, a (Fin.castAdd r m) • E m := by
          rw [Fin.sum_univ_add]
          simp [h]
        refine (w419139.w885205 b.1 he (fun l => a (Fin.natAdd P.card l)) l).trans ?_
        rw [w681963]
        refine (w419139.v796781 b.1 w119982 w573381 w745764).trans (max_le le_rfl ?_)
        refine (w419139.v812981 b.1 w119982 _ _ fun m => Submodule.smul_mem _ _ (w120792 m)).trans
          (Finset.sup_le fun m _ => ?_)
        rw [w419139.v042732 b.1 w119982 _ (w120792 m)]
        exact (mul_le_of_le_one_right zero_le (w052936 m)).trans (hleft m)
  have w072884 : Submodule.span Ω (Set.range h) = X.R 2 0 := by
    apply le_antisymm
    · exact Submodule.span_le.2 (Set.range_subset_iff.2 w180800)
    · intro q hq
      have hsum : ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ X.R 2 0 :=
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (w120792 m)
      have w082384 : q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ W' := by
        refine ⟨Submodule.sub_mem _ hq hsum, fun β hβ => ?_⟩
        obtain ⟨m, rfl⟩ := w841737 β hβ
        rw [w375231 _ _ _ hq hsum, w984771 _ _ _ w120792]
        simp only [w409881]
        rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
        simp only [↓reduceIte]
        field_simp
        ring
      rw [← w671154] at w082384
      have e1 : q = (q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m) + ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m := by
        abel
      have hsub : Set.range e ⊆ Set.range h := Set.range_subset_iff.2 fun l => ⟨Fin.natAdd P.card l, by simp [h]⟩
      rw [e1]
      refine Submodule.add_mem _ (Submodule.span_mono hsub w082384) (Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd r m, by simp [h]⟩))
  have w725415 : ρ = P.card + r := by
    rw [← hρ]
    exact v885827.v596929 w551590 w072884
  have hpos : 0 < P.card + r := w725415 ▸ hρ ▸ w419139.v948563 w537204 hg
  subst w725415
  let η' : Fin (P.card + r) → F := Fin.append (fun m => c (en m) • E m) e
  let w : Fin (P.card + r) → Ω := Fin.append (fun m => c (en m)) fun _ => 1
  let io : S.w931005 → Fin (P.card + r) := fun β =>
    if hβ : β ∈ P then Fin.castAdd r (en.symm ⟨β, hβ⟩)
    else if hβ' : S.w224517 β ∈ P then Fin.castAdd r (en.symm ⟨S.w224517 β, hβ'⟩) else ⟨0, hpos⟩
  have hc0 : ∀ m, c (en m) ≠ 0 := fun m => (w924030 _ (en m).2).1
  have w680143 : (fun j => (w j)⁻¹ • η' j) = h := by
    funext j
    induction j using Fin.addCases with
    | left m => simp [w, η', h, inv_smul_smul₀ (hc0 m)]
    | right l => simp [w, η', h]
  have w567008 : LinearIndependent Ω η' := by
    have := w551590.v548843.units_smul (Fin.append (fun m => Units.mk0 (c (en m)) (hc0 m)) fun _ => 1)
    convert this using 1
    funext j
    induction j using Fin.addCases with
    | left m => simp [η', h]
    | right l => simp [η', h]
  have w043786 : ∀ i, η' i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left m => simpa [η'] using Submodule.smul_mem _ _ (w120792 m)
    | right l => simpa [η'] using (w706962 l).1
  have w354125 : ∀ m, io (en m) = Fin.castAdd r m := fun m => by simp [io, (en m).2]
  obtain ⟨m, w806463, hm⟩ := w419139.w227578 η η' hind w567008 fun i => w477261 ▸ w043786 i
  refine ⟨m, w, io, w806463, ?_⟩
  rw [hm]
  refine ⟨?_, ?_, w419139.v859438 w537204 hB hM hP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w680143]
    exact w551590
  · refine w419139.w371590 b.1 _ η' w567008 (fun i => ?_) ?_
    · induction i using Fin.addCases with
      | left m =>
        have hn : w460837 X 2 b.1 (c (en m) • E m) ≤ 1 := by
          rw [w419139.v042732 b.1 w119982 _ (w120792 m)]
          exact (mul_le_of_le_one_right zero_le (w052936 m)).trans (w924030 _ (en m).2).2.1.le
        simp only [η', Fin.append_left]
        refine ⟨Submodule.smul_mem _ _ (w120792 m), hn, fun β hβ =>
          (hI β hβ _ (Submodule.smul_mem _ _ (w120792 m)) hn).2 ?_⟩
        obtain ⟨m', rfl⟩ := w841737 β hβ
        rw [w744151 _ _ _ (w120792 m), w409881]
        split_ifs with hmm
        · subst hmm
          rw [map_mul, h2, mul_one]
        · rw [mul_zero, map_zero]
          exact zero_le
      | right l =>
        simp only [η', Fin.append_right]
        refine ⟨(w706962 l).1, (he.apply l).le, fun β hβ => (hI β hβ _ (w706962 l).1 (he.apply l).le).2 ?_⟩
        rw [(w706962 l).2 β hβ, map_zero]
        exact zero_le
    · rintro q ⟨hq, hn, w403134⟩
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (show q ∈ Submodule.span Ω (Set.range h)
        by rw [w072884]; exact hq)
      have ha : ∀ i, b.1 (a i) ≤ 1 := fun i => (w419139.w885205 b.1 w551590 a i).trans hn
      have hac : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ b.1 (c (en m)) := fun m => by
        have := (hI _ (en m).2 _ hq hn).1 (w403134 _ (en m).2)
        rwa [w721131, map_mul, h2, one_mul] at this
      refine ⟨Fin.append (fun m => a (Fin.castAdd r m) / c (en m)) fun l => a (Fin.natAdd P.card l),
        fun i => ?_, ?_⟩
      · induction i using Fin.addCases with
        | left m =>
          simp only [Fin.append_left]
          rw [map_div₀]
          exact div_le_one_of_le₀ (hac m) zero_le
        | right l => simpa using ha _
      · rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [η', h, Fin.append_left, Fin.append_right, smul_smul, div_mul_cancel₀ _ (hc0 _)]
  · intro β
    by_cases hβ : β ∈ P
    · have hβ' := w419139.v859438 w537204 hB hM hP β hβ
      have w882716 : S.w224517 (S.w224517 β) ∈ P := by rw [S.w460929]; exact hβ
      simp only [io, hβ, hβ', w882716, dite_true, dite_false]
      congr 2
      exact Subtype.ext (S.w460929 β)
    · by_cases hβ' : S.w224517 β ∈ P
      · simp [io, hβ, hβ']
      · simp [io, hβ, hβ', S.w460929]
  · intro β hβ β' hβ' w152338
    rw [Finset.mem_coe] at hβ hβ'
    simp only [io, hβ, hβ', ↓reduceDIte] at w152338
    exact congrArg Subtype.val (en.symm.injective (Fin.castAdd_injective _ _ w152338))
  · intro β hβ
    obtain ⟨m, rfl⟩ := w841737 β hβ
    rw [w354125]
    simpa [w] using (w924030 _ (en m).2).2.2.1
  · intro j hj
    induction j using Fin.addCases with
    | left m => exact absurd (w354125 m) (hj _ (en m).2)
    | right l => simp [w]
  · intro β hβ j
    obtain ⟨m, rfl⟩ := w841737 β hβ
    rw [congrFun w680143 j, w354125]
    have w759742 := w419139.w228450 w537204 hB hM (w180800 j) (w551590.apply j).le (en m)
    have hz : h j * M.gen X (en m) ^ 2 - (if j = Fin.castAdd r m then 1 else 0) ∈ M.v129527 (en m) := by
      split_ifs
      · exact w419139.w409953 w537204 w759742 (w419139.w976331 w537204 _)
      · rw [sub_zero]
        exact w759742
    refine ((w924030 _ (en m).2).2.2.2 _ hz).2 ?_
    have w763695 : mu (en m) (h j) = if j = Fin.castAdd r m then 2 else 0 := by
      induction j using Fin.addCases with
      | left i => simp [h, w409881]
      | right l =>
        simp only [h, Fin.append_right, (w706962 l).2 _ (en m).2]
        rw [eq_comm, ite_eq_right_iff]
        intro hh
        have := congrArg Fin.val hh
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    have w573381 : ∀ x : w877358 Ω F, M.Over x (en m) →
        x.val (h j * M.gen X (en m) ^ 2 - if j = Fin.castAdd r m then 1 else 0) =
          x.val (h j * M.gen X (en m) ^ 2) - if j = Fin.castAdd r m then 1 else 0 := by
      intro x hx
      split_ifs
      · rw [x.v701206 w537204.w482450 (w759742.1 x hx) ((w419139.w976331 w537204 _).1 x hx), x.v511997 w537204.w482450]
      · rw [sub_zero, sub_zero]
    rw [w573381 _ (hy _), w573381 _ (hy' _)]
    have e2 : (y (en m)).val (h j * M.gen X (en m) ^ 2) + (y' (en m)).val (h j * M.gen X (en m) ^ 2) =
        if j = Fin.castAdd r m then 2 else 0 := w763695
    rw [show ∀ u u' z : Ω, (u - z) + (u' - z) = (u + u') - 2 * z from fun u u' z => by ring, e2]
    split_ifs <;> norm_num

end w439130.w893729.v024315
