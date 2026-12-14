import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w637327

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}


theorem w908716 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : w553964 x ≤ w553964 y ↔ y ≤ x := by
  unfold w553964
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact_mod_cast Iff.rfl

theorem w654244 {r : ℕ} (v : Fin r → Ω) : ∑ i, v i • (1 : Matrix (Fin r) (Fin r) Ω) i = v := by
  ext j
  simp [Finset.sum_apply, Matrix.one_apply]

theorem w168864 (s δ J : ℝ) (hδ : 0 < δ) (w513829 : -s < J) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ s + q * J ∧ s + q * J ≤ max 0 s + δ := by
  by_cases hs : 0 ≤ s
  · exact ⟨0, le_rfl, zero_le_one, by simpa using hs, by simp [hs, hδ.le]⟩
  replace hs := not_le.1 hs
  have w632629 : 0 < J := by linarith
  have ha : -s / J < min 1 ((-s + δ) / J) := by
    refine lt_min ?_ ?_
    · rw [div_lt_one w632629]; exact w513829
    · exact div_lt_div_of_pos_right (by linarith) w632629
  obtain ⟨q, w094685, w423175⟩ := exists_rat_btwn ha
  have h1 : -s < q * J := by rwa [div_lt_iff₀ w632629] at w094685
  have h2 : (q : ℝ) * J < -s + δ := by
    have := (lt_min_iff.1 w423175).2
    rwa [lt_div_iff₀ w632629] at this
  have h0 : (0 : ℝ) < q := lt_trans (div_pos (by linarith) w632629) w094685
  refine ⟨q, by exact_mod_cast h0.le, by exact_mod_cast (lt_min_iff.1 w423175).1.le, by linarith, ?_⟩
  rw [max_eq_left hs.le]
  linarith

theorem v860310 (c : L) : t - algebraMap L Ω c ∈ (v752461.v906890 : v752461 L t).1 := by
  have h := (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem
    ((⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯) - ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩)
  simp only [map_sub] at h
  exact h

theorem w884299 (b : w267866 L t) {c c' : L} (h : b.1 (t - algebraMap L Ω c) < 1)
    (h' : b.1 (t - algebraMap L Ω c') < 1) : c = c' := by
  by_contra w713276
  have e := b.v328374 (sub_ne_zero.2 (Ne.symm w713276))
  have : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    have : algebraMap L Ω (c' - c) = (t - algebraMap L Ω c) - (t - algebraMap L Ω c') := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (b.1.map_sub _ _) (max_lt h h')
  exact absurd e this.ne

theorem w778838 (hB : v696127 L t) (w544947 : w476863 L t) {p : w267866 L t → Prop} (hp : w181039 p) (J : ℕ) :
    ∃ T : Finset L, T.card = J ∧ ∀ c ∈ T, ∀ b : w267866 L t, b.1 (t - algebraMap L Ω c) < 1 → p b := by
  obtain ⟨s, hs⟩ := w544947.finite v752461.v906890 p hp
  have hfin : {c : L | ∃ b' ∈ s, b'.1 (t - algebraMap L Ω c) < 1}.Finite := by
    have h1 : (⋃ b' ∈ (s : Set (w267866 L t)), {c : L | b'.1 (t - algebraMap L Ω c) < 1}).Finite :=
      s.finite_toSet.biUnion fun b' _ => Set.Subsingleton.finite fun c hc c' hc' => w884299 b' hc hc'
    refine h1.subset ?_
    rintro c ⟨b', hb', h⟩
    exact Set.mem_biUnion hb' h
  have := hB.char
  have : Infinite L := CharZero.infinite L
  obtain ⟨T, hT, hc⟩ := hfin.infinite_compl.exists_subset_card_eq J
  refine ⟨T, hc, fun c w251034 b hb => (hs b).resolve_right ?_⟩
  rintro ⟨b', hb', e⟩
  exact hT w251034 ⟨b', hb', by rwa [← e _ (v860310 c)]⟩



def v692533 (t : Ω) (T : Finset L) : Ω := ∏ c ∈ T, (t - algebraMap L Ω c)

theorem w567952 (hB : v696127 L t) (T : Finset L) : v692533 t T ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun c _ => sub_ne_zero.2 fun h => hB.trans ?_
  rw [h]
  exact isAlgebraic_algebraMap c

theorem w718245 (b : w267866 L t) (T : Finset L) (h : b.1 (v692533 t T) < 1) : ∃ c ∈ T,
    b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (v692533 t T) = b.1 (t - algebraMap L Ω c) ∧ b.1 t ≤ 1 := by
  obtain ⟨c, hc, hlt⟩ : ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 := by
    by_contra hn
    push Not at hn
    refine absurd h (not_lt.2 ?_)
    rw [v692533, map_prod]
    exact Finset.one_le_prod hn
  refine ⟨c, hc, hlt, ?_, ?_⟩
  · rw [v692533, map_prod, ← Finset.mul_prod_erase T _ hc, Finset.prod_eq_one, mul_one]
    intro c' hc'
    have w713276 : c ≠ c' := (Finset.ne_of_mem_erase hc').symm
    have e : t - algebraMap L Ω c' = (t - algebraMap L Ω c) + algebraMap L Ω (c - c') := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right, b.v328374 (sub_ne_zero.2 w713276)]
    rwa [b.v328374 (sub_ne_zero.2 w713276)]
  · have e := b.1.map_add (t - algebraMap L Ω c) (algebraMap L Ω c)
    rw [sub_add_cancel] at e
    exact e.trans (max_le hlt.le (b.v179990 c))

theorem w198103 (b : w267866 L t) (T : Finset L) :
    w553964 (b.1 (v692533 t T)) - T.card * w553964 (max 1 (b.1 t)) = if b.1 (v692533 t T) < 1 then w553964 (b.1 (v692533 t T)) else 0 := by
  split_ifs with h
  · obtain ⟨c, -, -, -, ht⟩ := w718245 b T h
    simp [max_eq_left ht, w094607]
  by_cases ht : b.1 t ≤ 1
  · have hle : b.1 (v692533 t T) ≤ 1 := by
      rw [v692533, map_prod]
      exact Finset.prod_le_one fun c _ => b.1.map_sub_le ht (b.v179990 c)
    have e : b.1 (v692533 t T) = 1 := le_antisymm hle (not_lt.1 h)
    simp [e, max_eq_left ht, w094607]
  · push Not at ht
    have e : b.1 (v692533 t T) = b.1 t ^ T.card := by
      rw [v692533, map_prod, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun c _ => Valuation.map_sub_eq_of_lt_left _ ?_
      exact lt_of_le_of_lt (b.v179990 c) ht
    rw [e, w814998, max_eq_right ht.le]
    ring



variable {r : ℕ}

theorem w447942 (k : w032377) (hB : v696127 L t) {ν : w267866 L t → (Fin r → Ω) → ℝ≥0}
    (hν : w092911 ν (⊤ : Submodule Ω (Fin r → Ω))) (κ : Fin r → Ω) :
    w181039 fun b : w267866 L t => w430315 b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1 := by
  have dl := k.w246212.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  have w217862 : Submodule.span Ω (Set.range (1 : Matrix (Fin r) (Fin r) Ω)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    rw [← w654244 v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent Ω (1 : Matrix (Fin r) (Fin r) Ω) := by
    have e : (1 : Matrix (Fin r) (Fin r) Ω) = ⇑(Pi.basisFun Ω (Fin r)) := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e]
    exact (Pi.basisFun Ω (Fin r)).linearIndependent
  have h1 := (dl.basis ν r (1 : Matrix (Fin r) (Fin r) Ω) (by rw [w217862]; exact hν) hli).2.2.2
  have h2 := w441816 (k.w453110 hB) (Finset.univ.image κ)
  exact w633383 ((k.w453110 hB).both _ _ h1 h2) fun b hb =>
    ⟨hb.1, fun i => (hb.2 (κ i) (Finset.mem_image_of_mem κ (Finset.mem_univ i))).1⟩

theorem v263823 (hB : v696127 L t) (π : Ω) (q : ℚ) : ∃ u : Ω, u ^ q.den = π ^ q.num.toNat := by
  have := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq _ q.den_pos

theorem w947122 {π u : Ω} {q : ℚ} (hπ : π ≠ 0) (hu : u ^ q.den = π ^ q.num.toNat) : u ≠ 0 := by
  rintro rfl
  rw [zero_pow q.den_pos.ne'] at hu
  exact pow_ne_zero _ hπ hu.symm

theorem w448264 {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (hq : 0 ≤ q) (hu : u ^ q.den = π ^ q.num.toNat) :
    w553964 (b u) = q * w553964 (b π) := by
  have h := congrArg (fun x => w553964 (b x)) hu
  simp only [map_pow, w814998] at h
  have hn : ((q.num.toNat : ℕ) : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
  rw [hn] at h
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
  linarith

theorem w318352 {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (w190203 : 0 ≤ q) (w094685 : q ≤ 1) (hπ : π ≠ 0)
    (hu : u ^ q.den = π ^ q.num.toNat) (h : b π < 1) : b u ≤ 1 ∧ b π ≤ b u := by
  have e := w448264 (b := b) w190203 hu
  have w350519 : 0 < b π := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 hπ)
  have pu : 0 < b u := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 (w947122 hπ hu))
  have w702372 : 0 ≤ w553964 (b π) := by
    rw [← w094607]
    exact (w908716 one_pos w350519).2 h.le
  have w651868 : (q : ℝ) ≤ 1 := by exact_mod_cast w094685
  have w363424 : (0 : ℝ) ≤ q := by exact_mod_cast w190203
  constructor
  · refine (w908716 one_pos pu).1 ?_
    rw [w094607, e]
    exact mul_nonneg w363424 w702372
  · refine (w908716 pu w350519).1 ?_
    rw [e]
    exact mul_le_of_le_one_left w702372 w651868

def w303964 (ν : w267866 L t → (Fin r → Ω) → ℝ≥0) (π : Ω) (u : Fin r → Ω) : w267866 L t → (Fin r → Ω) → ℝ≥0 :=
  fun b v => if b.1 π < 1 then Finset.univ.sup fun i => b.1 (u i * v i) else ν b v

theorem w440373 {ν : w267866 L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : w267866 L t} (h : b.1 π < 1)
    (v : Fin r → Ω) : w303964 ν π u b v = Finset.univ.sup fun i => b.1 (u i * v i) := by
  simp [w303964, h]

theorem w284987 {ν : w267866 L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : w267866 L t} (h : ¬b.1 π < 1)
    (v : Fin r → Ω) : w303964 ν π u b v = ν b v := by
  simp [w303964, h]

theorem w513037 (b : Valuation Ω ℝ≥0) {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    w430315 b (fun v : Fin r → Ω => Finset.univ.sup fun i => b (u i * v i)) (Matrix.diagonal fun i => (u i)⁻¹) := by
  intro a
  have e : ∑ i, a i • (Matrix.diagonal fun i => (u i)⁻¹) i = fun j => a j * (u j)⁻¹ := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply]
  simp only [e]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_inv_cancel₀ (hu i), mul_one]

theorem w836509 {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    Submodule.span Ω (Set.range (Matrix.diagonal fun i => (u i)⁻¹)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have e : ∑ i, (v i * u i) • (Matrix.diagonal fun i => (u i)⁻¹) i = v := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply, hu j]
  rw [← e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end w637327

open w637327

theorem w686627 : w707204 := by
  intro k w265582 w075152 L Ω _ _ _ t hB r ν hν κ ε hκ hε
  have w544947 := k.w453110 hB
  have hI := w544947.w327158
  have hA := w544947.both
  obtain ⟨s, hs⟩ : ∃ s : Fin r → ℝ, ∀ i, s i = v791119 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i :=
    ⟨_, fun _ => rfl⟩
  have w522544 : 0 < ε / (r + 1) := by positivity
  obtain ⟨J, w513829⟩ : ∃ J : ℕ, ∀ i, -s i < J := by
    refine ⟨⌈∑ i, |s i|⌉₊ + 1, fun i => ?_⟩
    have h1 : -s i ≤ ∑ j, |s j| := (neg_le_abs (s i)).trans
      (Finset.single_le_sum (f := fun j => |s j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    push_cast
    linarith [Nat.le_ceil (∑ j, |s j|)]
  choose q w190203 w094685 w102908 w564215 using fun i => w168864 (s i) (ε / (r + 1)) J w522544 (w513829 i)
  obtain ⟨T, w697923, hT⟩ := w778838 hB w544947 (w447942 k hB hν κ) J
  have w452736 : v692533 t T ≠ 0 := w567952 hB T
  choose u hu using fun i => v263823 hB (v692533 t T) (q i)
  have hu0 : ∀ i, u i ≠ 0 := fun i => w947122 w452736 (hu i)
  have w245098 : ∀ b : w267866 L t, b.1 (v692533 t T) < 1 →
      (w430315 b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1) ∧
        ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (v692533 t T) = b.1 (t - algebraMap L Ω c) := by
    intro b h
    obtain ⟨c, hc, hlt, he, -⟩ := w718245 b T h
    exact ⟨hT c hc b hlt, c, hc, hlt, he⟩
  have hle : w303964 ν (v692533 t T) u ≤ ν := by
    intro b v
    by_cases h : b.1 (v692533 t T) < 1
    · have w041700 := (w245098 b h).1.1 v
      rw [w654244] at w041700
      rw [w440373 h, w041700]
      refine Finset.sup_mono_fun fun i _ => ?_
      rw [map_mul]
      exact mul_le_of_le_one_left (by positivity) (w318352 (w190203 i) (w094685 i) w452736 (hu i) h).1
    · rw [w284987 h]
  have w057948 : w092911 (w303964 ν (v692533 t T) u) (⊤ : Submodule Ω (Fin r → Ω)) := by
    obtain ⟨hl, N, r', e, w671154, w795422, hae⟩ := hν
    obtain ⟨N', hNN, hA', -⟩ := w544947.level N
      (insert (v692533 t T) ((Finset.univ.image fun p : Fin r' × Fin r => e p.1 p.2) ∪ Finset.univ.image u))
    have fix : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (x : Ω), x ∈ N'.1 → γ x = x := fun γ x hx => γ.commutes ⟨x, hx⟩
    refine ⟨fun b => ?_, N', r', e, w671154, ?_, ?_⟩
    · by_cases h : b.1 (v692533 t T) < 1
      · exact ⟨r, _, w836509 hu0, (w513037 b.1 hu0).congr fun v _ => (w440373 h v).symm⟩
      · exact (hl b).congr fun v _ => (w284987 h v).symm
    · intro γ b b' w495259 a
      have w159849 : γ (v692533 t T) = v692533 t T := fix γ _ (hA' _ (Finset.mem_insert_self _ _))
      have w338389 : ∀ i, γ (u i) = u i := fun i => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))))
      have w621253 : ∀ i j, γ (e i j) = e i j := fun i j => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p : Fin r' × Fin r => e p.1 p.2)
          (Finset.mem_univ (i, j))))))
      have hb : b'.1 (v692533 t T) = b.1 (v692533 t T) := by rw [w495259, w159849]
      by_cases h : b.1 (v692533 t T) < 1
      · rw [w440373 h, w440373 (hb ▸ h)]
        refine Finset.sup_congr rfl fun i _ => ?_
        have key : γ ((∑ j, a j • e j) i) = (∑ j, γ (a j) • e j) i := by
          simp [Finset.sum_apply, map_sum, map_mul, w621253]
        rw [w495259, map_mul, w338389, key]
      · rw [w284987 h, w284987 (by rwa [hb])]
        exact w795422 (v388482 hNN γ) b b' w495259 a
    · obtain ⟨a, ha, hp⟩ := hA _ _ hae (⟨v692533 t T, w452736, fun b hb => hb⟩ : w181039 fun b : w267866 L t => b.1 (v692533 t T) = 1)
      refine ⟨a, ha, fun b hb => (hp b hb).1.congr fun v _ => (w284987 ?_ v).symm⟩
      rw [(hp b hb).2]
      exact lt_irrefl 1
  have w463900 : w258027 (w303964 ν (v692533 t T) u) κ := by
    obtain ⟨Z, w512847⟩ := hκ
    refine ⟨Z ∪ T, fun b => ?_⟩
    by_cases h : b.1 (v692533 t T) < 1
    · obtain ⟨⟨-, w169478⟩, c, hc, -, he⟩ := w245098 b h
      refine ⟨c, Finset.mem_union_right _ hc, fun v w573381 => ?_⟩
      rw [w440373 h, Finset.sup_le_iff] at w573381
      rw [dotProduct, Finset.sum_mul]
      refine Valuation.map_sum_le _ fun i _ => ?_
      have h2 := (w318352 (w190203 i) (w094685 i) w452736 (hu i) h).2
      have w731994 := w573381 i (Finset.mem_univ i)
      rw [map_mul] at w731994
      rw [map_mul, map_mul, ← he]
      calc b.1 (κ i) * b.1 (v i) * b.1 (v692533 t T) ≤ 1 * b.1 (v i) * b.1 (u i) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (w169478 i) (by positivity)) h2 (by positivity) (by positivity)
        _ = b.1 (u i) * b.1 (v i) := by ring
        _ ≤ 1 := w731994
    · obtain ⟨c, hc, w144612⟩ := w512847 b
      exact ⟨c, Finset.mem_union_left _ hc, fun v w573381 => w144612 v (by rwa [w284987 h] at w573381)⟩
  obtain ⟨⟨m, hm⟩, -, hdiag⟩ := w075152 L Ω t hB r ν hν 1 (by simp)
  obtain ⟨-, hsum', w574629⟩ := w075152 L Ω t hB r (w303964 ν (v692533 t T) u) w057948 1 (by simp)
  let m₀ : w267866 L t → Matrix (Fin r) (Fin r) Ω := fun b => if b.1 (v692533 t T) < 1 then 1 else m b
  let m₁ : w267866 L t → Matrix (Fin r) (Fin r) Ω := fun b =>
    if b.1 (v692533 t T) < 1 then Matrix.diagonal (fun i => (u i)⁻¹) else m b
  have w404670 : w279396 ν 1 m₀ := by
    intro b
    by_cases h : b.1 (v692533 t T) < 1
    · simp only [m₀, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.one_apply_ne (ne_of_lt hij), (w245098 b h).1.1⟩
    · simp only [m₀, h, ite_false]
      exact hm b
  have w857782 : w279396 (w303964 ν (v692533 t T) u) 1 m₁ := by
    intro b
    by_cases h : b.1 (v692533 t T) < 1
    · simp only [m₁, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.diagonal_apply_ne _ (ne_of_lt hij),
        (w513037 b.1 hu0).congr fun v _ => (w440373 h v).symm⟩
    · simp only [m₁, h, ite_false]
      exact ⟨(hm b).1, (hm b).2.congr fun v _ => (w284987 h v).symm⟩
  have w733344 := w265582.w607319 L Ω t hB
  have hP := w544947.product (v692533 t T) w452736
  let φ : w267866 L t → ℝ := fun b => w553964 (b.1 (v692533 t T)) - T.card * w553964 (max 1 (b.1 t))
  have w398641 : v114827 φ := v114827.map₂ hA (fun x y => x - T.card * y) (by simp) hP.1 w733344.1
  have w584886 : v463997 φ = J := by
    have w344415 : v114827 ((T.card : ℝ) • fun b : w267866 L t => w553964 (max 1 (b.1 t))) :=
      v114827.map₂ hA (fun x _ => T.card * x) (by simp) w733344.1 w733344.1
    have e1 : φ = (fun b => w553964 (b.1 (v692533 t T))) - (T.card : ℝ) • (fun b : w267866 L t => w553964 (max 1 (b.1 t))) := by
      funext b
      simp [φ]
    rw [e1, hI.v121055 hA hP.1 w344415, hI.smul _ _ w733344.1, hP.2, w733344.2.1, w697923]
    ring
  have w424931 : ∀ i, v791119 (Ω := Ω) (w303964 ν (v692533 t T) u) (1 : Matrix (Fin r) (Fin r) Ω) i = s i + q i * J := by
    intro i
    obtain ⟨-, hs0, hm0⟩ := hdiag m₀ w404670 i
    obtain ⟨-, -, hm1⟩ := w574629 m₁ w857782 i
    have hqs : v114827 ((q i : ℝ) • φ) := v114827.map₂ hA (fun x _ => q i * x) (by simp) w398641 w398641
    have w167635 : (fun b : w267866 L t => -w553964 (b.1 (m₁ b i i))) = (fun b => -w553964 (b.1 (m₀ b i i))) + (q i : ℝ) • φ := by
      funext b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m₀, m₁, φ]
      rw [w198103 b T]
      by_cases h : b.1 (v692533 t T) < 1
      · simp only [h, ite_true, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, map_one, w094607, map_inv₀, w012748,
          w448264 (b := b.1) (w190203 i) (hu i)]
        ring
      · simp only [h, ite_false]
        ring
    rw [← hm1, w167635, hI.add _ _ hs0 hqs, hI.smul _ _ w398641, hm0, w584886, hs]
  refine ⟨w303964 ν (v692533 t T) u, w057948, hle, w463900, fun i => ?_, ?_⟩
  · rw [w424931 i]
    exact w102908 i
  · rw [← hsum']
    simp only [w424931]
    have hr : (r : ℝ) * (ε / (r + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ∑ i, (s i + q i * J) ≤ ∑ i, (max 0 (s i) + ε / (r + 1)) :=
          Finset.sum_le_sum fun i _ => w564215 i
      _ = ∑ i, max 0 (s i) + r * (ε / (r + 1)) := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ ∑ i, max 0 (v791119 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε := by
          simp only [hs]
          linarith

end w439130.w893729.v024315
