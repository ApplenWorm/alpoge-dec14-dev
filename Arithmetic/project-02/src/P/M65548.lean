import P.M99564
import P.M12711

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

def w386750 : Prop := w147547 fun F K _ _ _ _ _ _ C => ∀ (X : Frame w687479 K) (s N g ν : ℕ) (b : Fin s → w687479)
  (l : FinitePlace F) (W : Finset ℕ) (G : ∀ w, Fin (dim g w) → K), w566199 C X b N → w236986 w687479 K = g → 2 ≤ g →
  (∀ w ∈ W, 2 ≤ w) → l N.factorial = 1 → w236742 C X g l ν G → ∀ v β, w652623 v l → ⇑v = v115716 β → w767388 β X b W G ν

def w073941 : Prop := w147547 fun F K _ _ _ _ _ _ C => ∀ (X : Frame w687479 K) (s g ν : ℕ) (b : Fin s → w687479)
  (l : FinitePlace F) (W : Finset ℕ) (e G : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue w687479 ℝ) (t κ : ℝ),
  v782116 X b → w236986 w687479 K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → (∀ w ∈ W, ∀ j, C.v542217 F (e w j)) →
  (∀ w ∈ W, ∀ j, C.v542217 F (G w j)) → (∀ v β, w652623 v l → ⇑v = v115716 β → w767388 β X b W G ν) → IsNonarchimedean v₀ → 0 < t →
  (∀ a : F, v₀ (up a) = l a ^ t) → (∀ w ∈ W, w623087 v₀ X b w (e w) (t * κ)) →
  ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧
    ∀ (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (ρ : F), l ρ < 1 →
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) * Real.exp κ ≤ l ρ) → (∀ w ∈ W, (c w).det ≠ 0) ∧
        (∀ v β, w652623 v l → ⇑v = v115716 β → w767388 β X b W (v481252 e c) ν) ∧ ∀ v, w652623 v l → ∀ w ∈ W,
          ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) w687479,
            (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, v481252 e c w i = G w i + ∑ j, A i j • G w j

section

variable {K : Type} [Field K] [Algebra w687479 K] {v : AbsoluteValue w687479 ℝ} (w573381 : IsNonarchimedean v) {N : ℕ}
  {e e' : Fin N → K} {t t' : ℕ → ℝ} {X : Frame w687479 K} {s : ℕ} {b : Fin s → w687479}

include w573381

theorem v812981 {ι : Type} (s : Finset ι) (a : ι → w687479) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (a i) ≤ t) :
    v (∑ i ∈ s, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (w573381 a b).trans (max_le ha hb)) (by simpa) h

theorem w080381 {r : ℕ} (c : Fin r → w687479) {ψ : K} {φ : Fin r → K} (h₀ : w893729.w067722 v e N t ψ)
    (h : ∀ i, w893729.w067722 v e N t' (φ i)) (hc : ∀ i j, v (c i) * t' j ≤ t j) : w893729.w067722 v e N t (ψ + ∑ i, c i • φ i) := by
  choose a h1 h2 using h
  obtain ⟨a₀, rfl, h3⟩ := h₀
  refine ⟨fun j => a₀ j + ∑ i, c i * a i j, ?_, fun j hj => (w573381 _ _).trans (max_le (h3 j hj)
    (v812981 w573381 _ _ ((v.nonneg _).trans (h3 j hj)) fun i _ => ?_))⟩
  · simp only [h1, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (h2 i j hj) (v.nonneg _)).trans (hc i j)

theorem w709556 {w ν : ℕ} (li : LinearIndependent w687479 e) (n1 : w623087 v X b w e 0) (w570428 : w623087 v X b w e' 0)
    {A : Matrix (Fin N) (Fin N) w687479} (he : ∀ i, e' i = e i + ∑ j, A i j • e j) (ht : ∀ j, t j ≤ 1)
    (hA : ∀ i j, v (A i j) ≤ t j) (w654578 : ∀ j < ν, t j ≤ t' j) {φ : K} (h : w893729.w067722 v e N t φ) : w893729.w067722 v e' ν t' φ := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', h'⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).1
    (show ∑ j, c j • e j ∈ Submodule.span w687479 (.range e') by
      rw [w570428.1, ← n1.1]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have int : ∀ i, v (c' i) ≤ 1 := fun i => by
    have a1 := (w570428.2 c').1
    have a2 := (n1.2 c).2
    rw [Real.exp_zero, one_mul] at a1 a2
    rw [h'] at a1
    exact (le_ciSup (Finite.bddAbove_range fun i => v (c' i)) i).trans (a1.trans (a2.trans
      (Real.iSup_le (fun j => (hc j j.2).trans (ht j)) zero_le_one)))
  have eq : ∀ j, c' j + ∑ i, c' i * A i j = c j := Fintype.linearIndependent_iffₛ.1 li _ _ (by
    rw [← h']
    simp only [he, smul_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm])
  refine ⟨c', h'.symm, fun j hj => le_trans ?_ (w654578 j hj)⟩
  rw [eq_sub_of_add_eq (eq j), sub_eq_add_neg]
  refine (w573381 _ _).trans (max_le (hc j j.2) ?_)
  rw [v.map_neg]
  refine v812981 w573381 _ _ ((v.nonneg _).trans (hc j j.2)) fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (int i)).trans (hA i j)

theorem w827622 {g n₀ n₁ ν T : ℕ} {G G' : ∀ w, Fin (dim g w) → K} {q : w687479} {m : ℕ → ℕ} (hq : v q ≤ 1)
    (hm : ∀ j, m j ≤ T + 1) (li : LinearIndependent w687479 (G (2 * n₀ + n₁ + 1)))
    (n1 : w623087 v X b (2 * n₀ + n₁ + 1) (G (2 * n₀ + n₁ + 1)) 0)
    (w570428 : w623087 v X b (2 * n₀ + n₁ + 1) (G' (2 * n₀ + n₁ + 1)) 0)
    (hA : ∀ w ∈ v673867 n₀ n₁, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) w687479,
      (∀ i j, v (A i j) ≤ v q ^ (T + 1)) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j)
    (h : w262278 v X n₀ n₁ G q ν m) : w739545 v X n₀ n₁ G' q ν m 0 := by
  have q0 := v.nonneg q
  have w087246 : ∀ k, v q ^ k ≤ 1 := fun k => pow_le_one₀ q0 hq
  have w105579 : v q ^ (T + 1) ≤ v q := by simpa using pow_le_pow_of_le_one q0 hq (Nat.le_add_left 1 T)
  have lin : ∀ w ∈ v673867 n₀ n₁, ∀ (t t' : ℕ → ℝ) (f : K →ₗ[w687479] K) i, (∀ j, 0 ≤ t' j ∧ v q ^ (T + 1) * t' j ≤ t j) →
      w893729.w067722 v (G (2 * n₀ + n₁ + 1)) _ t (f (G w i)) → (∀ j, w893729.w067722 v (G (2 * n₀ + n₁ + 1)) _ t' (f (G w j))) →
        w893729.w067722 v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) t (f (G' w i)) := fun w hw t t' f i ht h1 h2 => by
    obtain ⟨A, a1, a2⟩ := hA w hw
    simp only [a2, map_add, map_sum, map_smul]
    exact w080381 w573381 _ h1 h2 fun k j => (mul_le_mul_of_nonneg_right (a1 i k) (ht j).1).trans (ht j).2
  have w976354 := fun w hw (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) f i h =>
    lin w hw t t f i (fun j => ⟨ht j, mul_le_of_le_one_left (ht j) (w087246 _)⟩) (h i) h
  obtain ⟨A, a1, a2⟩ := hA (2 * n₀ + n₁ + 1) (by simp [v673867])
  refine ⟨fun i i' l => ?_, fun i l hi => ?_⟩
  · have t0 : ∀ j, 0 ≤ if j < ν then v q ^ m j else 1 := fun j => by split_ifs <;> positivity
    refine w709556 w573381 li n1 w570428 a2 (t := fun j => if j < ν then v q ^ m j else 1)
      (fun j => by split_ifs <;> simp [w087246]) (fun i j => (a1 i j).trans ?_) (fun j hj => by simp [hj]) ?_
    · split_ifs
      exacts [pow_le_pow_of_le_one q0 hq (hm j), w087246 _]
    refine w976354 n₁ (by simp [v673867]) _ t0 (.mulLeft w687479 _) l fun l => ?_
    refine w976354 n₀ (by simp [v673867]) _ t0 (.mulRight w687479 (G n₁ l) ∘ₗ
      (.mulLeft w687479 (G' n₀ i) ∘ₗ X.D - .mulRight w687479 (X.D (G' n₀ i)))) i' fun i' => ?_
    exact w976354 n₀ (by simp [v673867]) _ t0 (.mulRight w687479 (G n₁ l) ∘ₗ
      (.mulRight w687479 (X.D (G n₀ i')) - .mulLeft w687479 (G n₀ i') ∘ₗ X.D)) i fun i => h.wr i i' l
  · have t1 : ∀ (p : Prop) [Decidable p], v q ≤ (if p then v q else 1) ∧ (if p then v q else 1) ≤ 1 := fun p _ => by
      split_ifs <;> simp [hq]
    refine w709556 w573381 li n1 w570428 a2 (t := fun j => if ν ≤ i ∧ j < ν then v q else 1) (fun j => (t1 _).2)
      (fun i j => (a1 i j).trans (w105579.trans (t1 _).1)) (fun j hj => by simp [hi, hj]) ?_
    refine w976354 _ (by simp [v673867]) _ (fun j => q0.trans (t1 _).1) (.mulLeft w687479 _) l fun l => ?_
    exact lin 2 (by simp [v673867]) _ (fun _ => 1) (.mulRight w687479 (G _ l)) i
      (fun j => ⟨zero_le_one, (mul_one _).trans_le (w105579.trans (t1 _).1)⟩) (h.sq i l)
      fun i => (h.sq i l).imp fun c h => ⟨h.1, fun j hj => (h.2 j hj).trans (t1 _).2⟩

end

theorem w983035 (hPL : w110534) (w204204 : w527779) (w147088 : w627925) (w489504 : w740555) (hW : w208598) (hO : w359712) :
    w386750 := by
  intro F K _ _ _ _ _ _ n C X s N g ν b l W G hP hgen hg w390048 w160814 ⟨T, h1, h2⟩ v β hA w573381
  obtain ⟨P⟩ := hPL.w473136 F
  have w795580 : v957260 X ≤ N := by have := hP.le; omega
  have w624338 : ∀ x, v x = (β x : ℝ) := fun x => congrFun w573381 x
  have w974297 : v (N.factorial : w687479) = 1 := hA.v032665 w160814
  have w621846 : β (N.factorial : w687479) = 1 := by
    have := w974297; rw [w624338] at this; exact_mod_cast this
  have hvp : v (P.p l : w687479) < 1 := hA.v830823 (P.lt l)
  have w746267 : β (P.p l : w687479) < 1 := by
    have := hvp; rw [w624338] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.v815630 a)
  have w739387 : ∀ c, ∀ ρ > 0, ∀ μ, v930162 β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.v542217 F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap w687479 K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := w147088 K X s b hP.branch v β N w573381 w795580 c ρ hρ μ hD
    obtain ⟨θ, w965683, w257143, w594300, w437934⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, w965683, ?_, fun w hw j => w594300 w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 w257143
      rwa [w974297, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := w437934 hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [w974297, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have w503105 := w390048 w hw
    rw [← w573381]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) w573381 w795580 w974297 hp0 hvp (by omega)
      (((w204204 K X).1 g w hgen hg w503105).2 _ (h1 w w503105).1) (h1 w w503105).1 (fun j c ρ hρ μ hD => ?_) (hCA w w503105)
    obtain ⟨θ, w965683, w663229, w594300, -⟩ := w739387 c ρ hρ μ hD
    exact w269476.low w965683 hρ w663229 (w594300 w w503105 j)
  · obtain ⟨θ, w965683, w663229, w594300, -⟩ := w739387 c ρ hρ μ hD
    exact w269476.low w965683 hρ w663229 (w594300 w (w390048 w hw) j)
  · have hR := w489504 F K n C X s N b β (P.p l) T i hP hp0 w746267
    refine ⟨hR.toFinset, fun ρ hρ w064593 μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.v542217 F φ} ∉ T := fun h => w064593 (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, w965683, w663229, w594300, w437934⟩ := w739387 (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := w437934 hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have w503105 := w390048 w hw
    obtain ⟨a, ha⟩ := h3 w w503105 j
    obtain ⟨a', ha'⟩ := h3 w w503105 j'
    exact hW K X s b hP.branch β N w w795580 w621846 (b i) ρ hρ μ hD θ (G w j) (G w j') a a' w965683 w663229
      (w594300 w w503105 j) (w594300 w w503105 j') ha ha'

theorem w781195 (T : Val.v602443) (hR : w377330) (hF : w527779) (hM : w701519) : w073941 := by
  intro F K _ _ _ _ _ _ n C X s g ν b l W e G v₀ t κ hP hg h2 hW w499687 he w979360 G2 w573381 ht w013595 hn
  have a₀ : w652623 v₀ l := ⟨w573381, t, ht, w013595⟩
  obtain ⟨β₀, hβ₀⟩ := T.w762185 w687479 v₀ (w448604 w573381)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → w623087 v₀ X b w f δ →
      w623087 v₀ X b w f' δ' → (∀ j, C.v542217 F (f j)) → (∀ j, C.v542217 F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 w570428 r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).1
        (show f' i ∈ Submodule.span w687479 (.range f) by rw [n1.1, ← w570428.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have w747348 := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have w583709 := (w570428.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → w687479) j • f' j = f' i by simp [Pi.single_apply]] at w583709
      rw [ha] at w747348
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← w013595, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact w747348.trans (mul_le_mul_of_nonneg_left (w583709.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (w378149 v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have w043592 : ∀ w ∈ W, w623087 v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).w305471 w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (w043592 w hw) (he w hw) (w979360 w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c ρ hρ hc => ?_⟩
  have mat : ∀ v, w652623 v l → ∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) w687479,
      (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, v481252 e c w i = G w i + ∑ j, A i j • G w j := fun v w573381 w hw => by
    obtain ⟨c', w747348, w583709⟩ := co w hw _ _ 0 _ (zero_add _) (w043592 w hw) (hn w hw) (w979360 w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => v812981 w573381.1 _ _ (v.nonneg _) fun j _ => ?_,
      fun i => ?_⟩
    · rw [w573381.v171196, map_mul]
      exact (mul_le_mul_of_nonneg_left (w747348 j k) (apply_nonneg _ _)).trans (hc w hw i j)
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← w583709]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  have good : ∀ v β, w652623 v l → ⇑v = v115716 β → w767388 β X b W (v481252 e c) ν := fun v β w573381 hβ =>
    hM K X s b hP β W g ν G _ w499687 (G2 v β w573381 hβ) fun w hw => (mat v w573381 w hw).imp fun A h => ⟨fun i j => by
      have := (h.1 i j).trans_lt ((w573381.v277543 ρ).2 hρ)
      rw [hβ] at this
      exact_mod_cast this, h.2⟩
  refine ⟨fun w hw h => ?_, good, mat⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F w687479)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).w305471 w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end w439130.w893729.v010040
