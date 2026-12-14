module
public import P.M47933
public import P.M04877
public import P.M70880
public import P.M97096
public import P.M23946
public import P.M19469
public import P.M94796
public import P.M65644
public import P.M19130

@[expose] public section

noncomputable section
namespace w439130.V.w402570
open w313156 w351061 NumberField Height MvPolynomial Module w439130.V.v878938

def rhs (S : System) {F : Type} [Field F] [NumberField F] (ε C : ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, w485692 S.β x (S.β (.inl s)) + ε * ∑ b, w485692 S.β x b + (Real.log |(discr F : ℝ)| + C)

def v475981 (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.v724991 x v → S.w536890 e x ∨ logHeight (S.w349835 v) ≤ rhs S ε C x

variable {d : ℕ} (w737560 : w389554 {d} fun C L => L + C)
include w737560

open v249888 in
theorem w706643 (S : System) (lead : S.B → S.σ) (M : S.v827334 lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Finset M.P.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : v294081 M.P.K F), S.v724991 x v →
        (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
        ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
          (∀ w, S.w105166 lead x v (a w) ≠ 0 ∧ ∀ t, S.w794167 lead x (a w) t ≠ 0) →
          (∀ w, S.w105166 lead x v (b w) ≠ 0 ∧ ∀ t, S.w794167 lead x (b w) t ≠ 0) →
          w449595 (S.w105166 lead x v) (S.w794167 lead x) a b ≤
            ε * logHeight (fun i => z.val (M.P.x i)) + (Real.log |(discr F : ℝ)| + C) := by
  classical
  obtain ⟨G₀, hG₀⟩ := w737560 M.P
    {k : S.Frame // (∀ i, v812463 M k i ≠ 0) ∧ M.P.w965591 (v812463 M k) ≠ 0} (fun k => v812463 M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  obtain ⟨C, hC⟩ := hG₀ d rfl
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.w107538 p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (v812463 M p.1 p.2)⁻¹), C, ?_⟩
  intro F _ _ hd x v z hx hG hq hX a b ha hb
  have w221785 : ∀ l, w271602 z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have w701051 : ∀ j l, M.P.w107538 j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.w107538 p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (v812463 M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (v812463 M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have w197245 : ∀ j l, w271602 z (M.P.w107538 j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, w701051 j l⟩) = v (M.free j).1 := by
      refine w103525 S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, w701051 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, w701051 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have w573381 := w271602.v078602 Finset.univ fun l =>
          (w271602.aeval w221785 (pderiv l (S.ρ i))).mul (w271602.v850030 (z := z) ⟨_, w701051 j l⟩)
        rw [← w936188, M.zero i, map_zero] at w573381
        rw [← w573381.v500185]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨w701051 j l, congrFun hw l⟩
  have hU : ∀ k i, w271602 z (v812463 M k i) (S.w794167 lead x k (M.free i)) := by
    intro k i
    simp only [v812463, System.w794167, div_eq_mul_inv]
    exact ((w221785 _).mul ((w221785 _).v308409 (hinv _))).add (w271602.natCast _)
  have w513829 : ∀ k, w271602 z (M.P.w965591 (v812463 M k)) (S.w105166 lead x v k) := by
    intro k
    have h := w271602.det (z := z) (M := Matrix.of fun i j => M.P.w107538 j (v812463 M k i) / v812463 M k i)
      fun i j => w228253 (M.P.w107538 j) (k.2.2 (M.free i) : ℕ) (w221785 _) (w221785 _) (hinv _) (w197245 j _)
        (w197245 j _) (hUinv k i)
    refine h.v498551 ?_
    rw [System.w105166, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have w847363 : ∀ k, (S.w105166 lead x v k ≠ 0 ∧ ∀ t, S.w794167 lead x k t ≠ 0) →
      (∀ i, v812463 M k i ≠ 0) ∧ M.P.w965591 (v812463 M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.v500185
    · have h := w513829 k
      rw [h0] at h
      exact h.v500185
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, w847363 _ (ha w)⟩) (fun w => ⟨b w, w847363 _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold w449595
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(w513829 (a w)).v994837]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.w794167 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (v812463 M (b w) i)) ≠ 1 := by
      have w573381 : ∀ i, z.val (v812463 M (b w) i) = S.w794167 lead x (b w) (M.free i) := fun i => (hU (b w) i).v994837
      simp only [w573381]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(w513829 (b w)).v994837]
    by_cases h : ∃ t, w (S.w794167 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

theorem w410580 (S : System) (lead : S.B → S.σ) (hl : S.w892719 lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v → S.w192684 lead x →
        S.w536890 e x ∨ logHeight (S.w349835 v) ≤ rhs S ε C x := by
  obtain ⟨k, M, hcov⟩ := w057239 v932612 exit S lead hl
  choose G w201609 hCf using fun j => w706643 w737560 S lead (M j) hε
  obtain ⟨e, H, hH, w740289, w167635⟩ := hcov G
  obtain ⟨c, hc⟩ := w965140 S lead hl
  refine ⟨e, ∑ j, |w201609 j| + c * d, ?_⟩
  intro F _ _ hd x v hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, w740289, hx⟩
  right
  obtain ⟨j, z, w382856, w500641, hzx⟩ := w167635 F x v hyp hn hx
  obtain ⟨a, b, ha, hb, w618899⟩ := hc F x v hyp hn
  have hfr := hCf j F hd x v z hyp w382856 w500641 hzx a b ha hb
  have w107972 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dif_pos h
  have w313712 : z.val 1 = 1 := by
    rw [w107972 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, w485692 S.β x b := by
    refine w078653 (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, w313712]
    · intro i
      rcases (M j).w734224 i with h | ⟨l, h⟩
      · left
        simp only [h, w313712]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, w107972 _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push_neg at hs
        exact absurd (w448752 S F x v hyp l hs) hxl
  have h1 : w201609 j ≤ ∑ i, |w201609 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (w201609 i)) (Finset.mem_univ j))
  have h2 := mul_le_mul_of_nonneg_left hy hε.le
  rw [hd] at w618899
  simp only [rhs]
  linarith

open w778159 in
theorem v983619 (S : System) {ε : ℝ} (hε : 0 < ε) : ∃ (e : ℕ) (C : ℝ), v475981 S d ε e C := by
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, 0, fun F _ _ _ x v _ => Or.inr ?_⟩
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero]
    exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)) (w441119 F)
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.w892719 lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := w410580 w737560 S lead hL hε
  refine ⟨max e 1, C, fun F _ _ hd x v hx => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, w354196 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with w215133
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have w197245 : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (w401155 c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (w277663 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have w048444 : S.v724991 (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [w044781 (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => w401155 c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, w197245]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => w993378 hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have w220495 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * w401155 c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [w197245]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => w220495 l, ← Finset.mul_sum, h4, mul_zero]
  have w912555 : S.w192684 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, w215133]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F hd _ _ w048444 w912555 with hE | hle
  ·
    obtain ⟨H, w152520, hHs, w387121⟩ := hE
    refine Or.inl ⟨H, w152520, w358252 (le_max_left e 1) hHs, ?_⟩
    obtain ⟨w093005, w121855⟩ := hHs.1
    have hs := w044781 (β := S.β ∘ Sum.inl) w121855 c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = w401155 c w093005 * aeval (x ∘ Sum.inl) H := hs
    rw [w387121] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (w993378 hc _)
  · right
    have hP : S.w349835 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.w349835 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.w349835]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, w485692 S.β (fun l => c (S.β l) * x l) b = w485692 S.β x b := fun b => by
      simp only [w485692]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : rhs S ε C (fun l => c (S.β l) * x l) = rhs S ε C x := by
      simp only [rhs, hH]
    rw [← hP, ← hR]
    exact hle

end w439130.V.w402570
