import P.M28213

open Set Filter Topology Metric Equiv w439130.w705092.Order w439130.w705092.v256363 w439130.w705092.w823593

namespace w439130.w705092.w494574.w561867

variable {k d n : ℕ}

private theorem w900905 {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs w890153 => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, w890153⟩

private theorem w716962 {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
    v394181 (insert i P) = v394181 P * gen i := by
  have key : ∀ l : List (Fin D), l.Pairwise (· < ·) → i ∈ l →
      l.filter (· ∈ insert i P) = l.filter (· ∈ P) ++ [i] := by
    intro l hl hi
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      rcases List.mem_cons.1 hi with rfl | hi'
      · have h1 : l.filter (· ∈ insert i P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [Finset.mem_insert, decide_eq_true_eq, not_or]
          exact ⟨this.ne', fun h => absurd (hP x h) (not_lt.2 this.le)⟩
        have h2 : l.filter (· ∈ P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [decide_eq_true_eq]
          exact fun h => absurd (hP x h) (not_lt.2 this.le)
        have h3 : i ∉ P := fun h => lt_irrefl _ (hP i h)
        rw [List.filter_cons, List.filter_cons, h1, h2]
        simp [h3]
      · have hai : a ≠ i := (hl.1 i hi').ne
        rw [List.filter_cons, List.filter_cons, ih hl.2 hi']
        by_cases ha : a ∈ P <;> simp [ha, hai]
  simp only [v394181, v333374]
  rw [key _ (List.pairwise_lt_finRange D) (List.mem_finRange i)]
  simp

private theorem w279717 (w649264 : w014962) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (D + 2) → Sym2 V} {g g' h h' : Order.v895175 (D + 2)} (hg : ∀ v, v380217 ε' v g' = v380217 ε v g)
    (hh : ∀ v, v380217 ε' v h' = v380217 ε v h) (v : V) : v380217 ε' v (g'⁻¹ * h') = v380217 ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (D + 2) → Sym2 V) w g h, v380217 e w (g * h) = v380217 e (v380217 e w g) h :=
    fun e w g h => (((w649264 D V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (D + 2) → Sym2 V) w, v380217 e w 1 = w := fun e w => (w649264 D V e w).2.1
  have inj : ∀ x y, v380217 ε x g = v380217 ε y g → x = y := by
    intro x y hxy
    have hx : v380217 ε (v380217 ε x g) g⁻¹ = x := by rw [← mul, mul_inv_cancel, one]
    have hy : v380217 ε (v380217 ε y g) g⁻¹ = y := by rw [← mul, mul_inv_cancel, one]
    rw [← hx, ← hy, hxy]
  have key : v380217 ε' v g'⁻¹ = v380217 ε v g⁻¹ := by
    apply inj
    have e1 : v380217 ε (v380217 ε' v g'⁻¹) g = v := by rw [← hg, ← mul, inv_mul_cancel, one]
    have e2 : v380217 ε (v380217 ε v g⁻¹) g = v := by rw [← mul, inv_mul_cancel, one]
    rw [e1, e2]
  rw [mul, mul, hh, key]

open Classical in
private theorem w826196 (cross : w348369) (edges : w924574) (Q : w653334 k d n)
    (u : w514595 k (d + 2) n) {a b h : ℝ} (hadm : w668408 u.1.1 a b h)
    (w700477 : ∀ p, (Q.R'.y (Q.all u) p).re ≠ a ∧ (Q.R'.y (Q.all u) p).re ≠ b ∧ (Q.R'.y (Q.all u) p).im ≠ h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, v380217 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u')
      (v394181 {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})) =
      v380217 (Q.ε' u) v (v394181 {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}) := by
  have w264725 : Continuous Q.all := (edges k d n Q).1
  have w107963 := fun w => ((edges k d n Q).2 w).2.2
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P : Finset (Fin (d + n + 2)) := {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}
    with hP
  have hoff : ∀ j, j ∉ P → Q.R'.y (Q.all u) j ∈ out := by
    intro j hj
    obtain ⟨ha, hb, hh⟩ := w700477 j
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo, not_and, not_lt] at hj
    simp only [hout, mem_union, mem_ofPred_eq]
    by_cases h1 : (Q.R'.y (Q.all u) j).re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < (Q.R'.y (Q.all u) j).re
    · exact Or.inl (Or.inr h2)
    have w660186 : a < (Q.R'.y (Q.all u) j).re ∧ (Q.R'.y (Q.all u) j).re < b :=
      ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm ha), lt_of_le_of_ne (not_lt.1 h2) hb⟩
    exact Or.inr (lt_of_le_of_ne (hj w660186) (Ne.symm hh))
  have hbo : IsOpen {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have w882716 : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have hdisj : ∀ T ∈ out, ¬(T.re ∈ Ioo a b ∧ T.im < h) := by
    intro T hT hT'
    simp only [hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have ht : ∀ p, Tendsto (fun w : w514595 k (d + 2) n => Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)) (𝓝 u)
      (𝓝 (Q.R'.y (Q.all u) p)) := fun p => (Q.R'.w305471 (Q.all u) p).comp (w264725.tendsto u)
  have w926895 : ∀ᶠ w in 𝓝 u, ∀ p, (p ∈ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈
      {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h}) ∧
      (p ∉ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : p ∈ P
      · have hp' : Q.R'.y (Q.all u) p ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} := by
          simpa [hP] using hp
        exact ((ht p).eventually_mem (hbo.mem_nhds hp')).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : p ∈ P
      · exact Eventually.of_forall fun _ h' => absurd hp h'
      · exact ((ht p).eventually_mem (w882716.mem_nhds (hoff p hp))).mono fun _ h' _ => h'
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re →
      (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) q)).re <
        (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have hcont : Continuous fun w : w514595 k (d + 2) n => w.1.1 := continuous_fst.comp continuous_subtype_val
  have w209888 := (hcont.tendsto u).eventually ((cross k (d + 2) Q.S u.1.1 a b h Q.pos hadm).2.2)
  filter_upwards [w926895, E2, w209888] with w h1 h2 h3 v
  have hat : ({p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h} : Finset _) =
      P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding := by
    ext j
    rw [Finset.mem_map_equiv]
    have hj : j = Q.R'.π (Q.all u) (Q.all w) ((Q.R'.π (Q.all u) (Q.all w)).symm j) :=
      (Equiv.apply_symm_apply _ j).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      by_contra hp
      have w454521 := (h1 _).2 hp
      rw [← hj] at w454521
      exact hdisj _ w454521 hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have w800715 : Q.R'.K (Q.all u) (Q.all w) (v394181 P) =
      v394181 (P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding) := by
    refine Q.R'.low _ _ P fun p hp q hq hqp => (Q.R'.sorted (Q.all w)).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have w371607 := (Q.R'.sorted (Q.all u)).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 w371607 with w795422 | ⟨w795422, w588651⟩
    · exact w795422
    · exfalso
      apply hq
      simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only at w795422 w588651
      exact ⟨w795422 ▸ hp.1, lt_trans w588651 hp.2⟩
  calc v380217 (Q.ε' w) v (Q.R'.K (Q.all u) (Q.all w) (v394181 P))
      = v380217 (Q.ε' w) v (v394181 {p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h}) := by
        rw [w800715, hat]
    _ = Q.S.M w.1.1 a b h v := (w107963 w a b h v h3.1).symm
    _ = Q.S.M u.1.1 a b h v := by rw [h3.2]
    _ = v380217 (Q.ε' u) v (v394181 P) := w107963 u a b h v hadm

private theorem w109592 (w649264 : w014962) (w284285 : w734492) (cross : w348369) (edges : w924574)
    (Q : w653334 k d n) (u : w514595 k (d + 2) n) (i : Fin (d + n + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, v380217 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) = v380217 (Q.ε' u) v (gen i) := by
  classical
  set y := Q.R'.y (Q.all u) with hy
  set Z : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range y with w508491
  have w512847 : Z.Finite := (((w284285 k (d + 2) Q.pos).2.2 u.1.1).2.1).union (finite_range y)
  have w687878 : ∀ j, y j ∈ Z := fun j => Or.inr ⟨j, rfl⟩
  have hinj : Function.Injective y := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  set c := (y i).re with hc
  set e := (y i).im with he
  obtain ⟨δ, hδ, w328243⟩ := w900905 (w512847.image Complex.re) c
  obtain ⟨η, hη, w427851⟩ := w900905 (w512847.image Complex.im) e
  have hcol : ∀ T ∈ Z, T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra w713276
    have h1 := w328243 T.re ⟨T, hT, rfl⟩ w713276
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have w908846 : ∀ T ∈ Z, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra w713276
    have := w427851 T.im ⟨T, hT, rfl⟩ w713276
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → w668408 u.1.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh w713276
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ (Or.inl hT) ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ (Or.inl hT) ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      exact w713276 (w908846 ⟨x, h⟩ (Or.inl hT) hh)
  have w700477 : ∀ h, |h - e| < η → h ≠ e → ∀ p, (y p).re ≠ c - δ / 2 ∧ (y p).re ≠ c + δ / 2 ∧ (y p).im ≠ h := by
    intro h hh w713276 p
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => w713276 ?_⟩
    · have := hcol _ (w687878 p) (by rw [hp]; exact ⟨le_rfl, by linarith⟩)
      linarith
    · have := hcol _ (w687878 p) (by rw [hp]; exact ⟨by linarith, le_rfl⟩)
      linarith
    · rw [← hp]
      exact w908846 _ (w687878 p) (by rw [hp]; exact hh)
  have h0 : |e - η / 2 - e| < η := by
    rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have h1 : |e + η / 2 - e| < η := by
    rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith
  have w795422 : ∀ j, (y j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (y j).re = c :=
    fun j hj => hcol _ (w687878 j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))), j < i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨w795422 j hj.1, by simp only; linarith [hj.2]⟩)
  have w627888 : ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) =
      insert i ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (y j).im = e
      · exact Or.inl (hinj (Complex.ext (w795422 j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra w112245
        exact hji (w908846 _ (w687878 j) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩))
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (v394181 ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))))⁻¹ *
      v394181 ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) := by
    rw [w627888, w716962 hlt, inv_mul_cancel_left]
  have w160042 := w826196 cross edges Q u (hadm _ h0 (by linarith)) (w700477 _ h0 (by linarith))
  have A1 := w826196 cross edges Q u (hadm _ h1 (by linarith)) (w700477 _ h1 (by linarith))
  filter_upwards [w160042, A1] with w w586492 g1 v
  rw [hgen, map_mul, map_inv]
  convert w279717 w649264 w586492 g1 v using 4

private theorem w322483 (w649264 : w014962) {D : ℕ} (i : Fin (D + 2)) : gen i ≠ (1 : Order.v895175 (D + 2)) := by
  intro h
  have L := w649264 D (Fin 2) (fun _ => s(0, 1)) 0
  have h1 := (L.2.2.2.1 i).1
  rw [h, L.2.1] at h1
  simp [v256363.v388146] at h1

private theorem w958171 (w649264 : w014962) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε : Fin (D + 2) → Sym2 V} {q : Fin (D + 2)} {v w : V} (c : Order.v895175 (D + 2)) (hq : ε q = s(w, w))
    (hc : v380217 ε v c⁻¹ = w) : v809484 ε v (c⁻¹ * gen q * c) ≠ 1 := by
  have w514107 : ∀ x g h, v380217 ε x (g * h) = v380217 ε (v380217 ε x g) h ∧ v809484 ε x (g * h) = v809484 ε x g * v809484 ε (v380217 ε x g) h :=
    fun x g h => ((w649264 D V ε x).2.2.2.2 g).1 h
  have hw := (w649264 D V ε w).2.2.2.1 q
  have w877104 : v380217 ε w (gen q) = w := by rw [hw.1, hq]; simp [v256363.v388146]
  have hlq : v809484 ε w (gen q) = gen q := by rw [hw.2, hq]; simp
  have w313712 : v809484 ε v c⁻¹ * v809484 ε w c = 1 := by
    have := (w514107 v c⁻¹ c).2
    rw [inv_mul_cancel, (w649264 D V ε v).2.2.1, hc] at this
    exact this.symm
  have hinv : v809484 ε w c = (v809484 ε v c⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right w313712
  intro h
  rw [(w514107 v _ c).2, (w514107 v c⁻¹ (gen q)).2, (w514107 v c⁻¹ (gen q)).1, hc, w877104, hlq, hinv] at h
  apply w322483 w649264 q
  have h' := congrArg (fun t => (v809484 ε v c⁻¹)⁻¹ * t * v809484 ε v c⁻¹) h
  simpa [mul_assoc] using h'

private theorem w069365 (edges : w924574) (Q : w653334 k d n) (u : w514595 k (d + 2) n)
    (i : Fin n) : ∀ᶠ u' in 𝓝 u, Q.R'.π (Q.all u) (Q.all u') (Q.m u i) = Q.m u' i := by
  have w264725 : Continuous Q.all := (edges k d n Q).1
  have w167635 : Continuous fun u' : w514595 k (d + 2) n => (u'.1.2 i).1 :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).fst
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [e])
  have w896373 : ∀ q, q ≠ Q.m u i → ∀ᶠ u' in 𝓝 u,
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    intro q hq
    have t1 := (Q.R'.w305471 (Q.all u) q).comp (w264725.tendsto u)
    have t2 := w167635.tendsto u
    have w713276 : Q.R'.y (Q.all u) q ≠ (u.1.2 i).1 := by
      rw [← (Q.point u i).1]
      exact fun e => hq (hinj e)
    exact (t1.prodMk_nhds t2).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (show (_, _) ∈ {x : ℂ × ℂ | x.1 ≠ x.2} from w713276))
  have w000881 : ∀ᶠ u' in 𝓝 u, ∀ q, q ≠ Q.m u i →
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : q = Q.m u i
    · exact Eventually.of_forall fun _ h => absurd hq h
    · exact (w896373 q hq).mono fun _ h _ => h
  filter_upwards [w000881] with u' hu'
  by_contra w713276
  have hq : (Q.R'.π (Q.all u) (Q.all u')).symm (Q.m u' i) ≠ Q.m u i := by
    intro e
    apply w713276
    rw [← e, Equiv.apply_symm_apply]
  apply hu' _ hq
  rw [Equiv.apply_symm_apply]
  exact (Q.point u' i).1

private theorem w444014 (vertex : w437155) (edges : w924574) (Q : w653334 k d n)
    (u : w514595 k (d + 2) n) (i : Fin n) (v : Fin k) (w573381 : w176398 Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, ∀ v', w176398 Q.S u'.1.1 (u'.1.2 i) v' →
      v380217 (Q.ε' u') v' (v394181 {q | Q.R'.π (Q.all u) (Q.all u') (Q.m u i) < q ∧
        (Q.R'.π (Q.all u) (Q.all u'))⁻¹ q < Q.m u i}) = v := by
  have w264725 : Continuous Q.all := (edges k d n Q).1
  set p := Q.m u i with hp
  set y := Q.R'.y (Q.all u) with hy
  set T := (u.1.2 i).1 with hT
  have hyp : y p = T := (Q.point u i).1
  have hinj : Function.Injective y := fun q q' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  have hV := (vertex k (d + 2) Q.S u.1.1 Q.pos (u.1.2 i) (u.2.2.1 i)).2 v w573381
  have hright : ∀ᶠ b in 𝓝[>] T.re, ∀ q, T.re < (y q).re → b < (y q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T.re < (y q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b, ⟨w632953, w751357⟩, w789912⟩ := ((hV.and hright).and self_mem_nhdsWithin).exists
  have w789912 : T.re < b := w789912
  have hf : Continuous fun u' : w514595 k (d + 2) n => (u'.1.1, u'.1.2 i) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  have w537404 := (hf.tendsto u).eventually w632953
  have ht : ∀ q, Tendsto (fun u' : w514595 k (d + 2) n => Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)) (𝓝 u)
      (𝓝 (y q)) := fun q => (Q.R'.w305471 (Q.all u) q).comp (w264725.tendsto u)
  have w795422 : ∀ q, Tendsto (fun u' : w514595 k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re)
      (𝓝 u) (𝓝 (y q).re) := fun q => (Complex.continuous_re.tendsto _).comp (ht q)
  have w588651 : ∀ q, Tendsto (fun u' : w514595 k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im)
      (𝓝 u) (𝓝 (y q).im) := fun q => (Complex.continuous_im.tendsto _).comp (ht q)
  have w926895 : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).re < (y q').re →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).re := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).re < (y q').re
    · exact ((w795422 q).eventually_lt (w795422 q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have E2 : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).im < (y q').im →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).im := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).im < (y q').im
    · exact ((w588651 q).eventually_lt (w588651 q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have w209888 : ∀ᶠ u' in 𝓝 u, ∀ q, ((y q).re < b → (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re < b) ∧
      (b < (y q).re → b < (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re) := by
    refine eventually_all.2 fun q => Eventually.and ?_ ?_
    · by_cases h : (y q).re < b
      · exact ((w795422 q).eventually (eventually_lt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : b < (y q).re
      · exact ((w795422 q).eventually (eventually_gt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [w069365 edges Q u i, w926895, E2, w209888, w537404] with u' h0 h1 h2 h3 hw v' hv'
  set π := Q.R'.π (Q.all u) (Q.all u') with hπ
  set y' := Q.R'.y (Q.all u') with hy'
  set T' := (u'.1.2 i).1 with hT'
  have hyp' : y' (π p) = T' := by rw [h0]; exact (Q.point u' i).1
  have hB := hw (u'.2.2.1 i) v' hv'
  have w190372 : ∀ᶠ b' in 𝓝[>] T'.re, ∀ q, T'.re < (y' q).re → b' < (y' q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T'.re < (y' q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b', ⟨⟨hadm, hM⟩, w347941⟩, w118257⟩ := ((hB.and w190372).and self_mem_nhdsWithin).exists
  have w118257 : T'.re < b' := w118257
  have key := ((edges k d n Q).2 u').2.2 b' b T'.im v' hadm
  refine Eq.trans ?_ (key.symm.trans hM)
  congr 2
  ext q
  obtain ⟨q0, rfl⟩ := π.surjective q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
  rw [show π⁻¹ (π q0) = q0 from by simp, ← hy']
  have w127067 : ∀ a c, a < c ↔ toLex ((y a).re, (y a).im) < toLex ((y c).re, (y c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u)).lt_iff_lt).symm
  have w523766 : ∀ a c, a < c ↔ toLex ((y' a).re, (y' a).im) < toLex ((y' c).re, (y' c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u')).lt_iff_lt).symm
  rw [w523766 (π p), w127067 q0 p, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, hyp', hyp]
  simp only
  have a1 := h1 q0 p
  have a2 := h1 p q0
  have a3 := h2 q0 p
  have w560602 := h2 p q0
  have w531508 := h3 q0
  rw [hyp', hyp] at a1 a2 a3 w560602
  rcases lt_trichotomy (y q0).re T.re with hr | hr | hr
  · have := a1 hr
    constructor
    · rintro ⟨h | h, _⟩ <;> [linarith; linarith [h.1]]
    · rintro ⟨⟨hb1, _⟩, _⟩
      linarith
  · rcases lt_trichotomy (y q0).im T.im with hi | hi | hi
    · have hA := a3 hi
      have w914168 := w531508.1 (by linarith)
      constructor
      · rintro ⟨h | h, _⟩
        · exact ⟨⟨w347941 _ h, w914168⟩, hA⟩
        · linarith [h.2]
      · rintro ⟨⟨hb1, _⟩, _⟩
        exact ⟨Or.inl (by linarith), Or.inr ⟨hr, hi⟩⟩
    · have e : q0 = p := hinj (by rw [hyp]; exact Complex.ext hr hi)
      subst e
      constructor
      · rintro ⟨_, h | h⟩
        · simp [hyp] at h
        · simp [hyp] at h
      · rintro ⟨⟨hb1, _⟩, _⟩
        rw [hyp'] at hb1
        linarith
    · have hA := w560602 hi
      constructor
      · rintro ⟨_, h | h⟩
        · linarith
        · linarith [h.2]
      · rintro ⟨_, h⟩
        linarith
  · have hA := w531508.2 (w751357 q0 hr)
    constructor
    · rintro ⟨_, h | h⟩
      · linarith
      · linarith [h.1]
    · rintro ⟨⟨_, hb2⟩, _⟩
      linarith

private theorem w736455 (w649264 : w014962) (vertex : w437155) (edges : w924574)
    (Q : w653334 k d n) (u : w514595 k (d + 2) n) (i : Fin n) (v : Fin k) (w573381 : w176398 Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, v809484 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen (Q.m u i))) ≠ 1 := by
  filter_upwards [w069365 edges Q u i, w444014 vertex edges Q u i v w573381]
    with u' hπ hab
  obtain ⟨v', hv', he⟩ := (Q.point u' i).2
  rw [Q.R'.lift (Q.all u) (Q.all u') (Q.m u i)]
  refine w958171 w649264 _ (w := v') (by rw [hπ]; exact he) ?_
  have L := w649264 (d + n) (Fin k) (Q.ε' u') v'
  rw [← hab v' hv', ← ((L.2.2.2.2 _).1 _).1, mul_inv_cancel, L.2.1]

private theorem w574539 (w265778 : w897473) (w778486 : w459383.w514462) (vertex : w437155)
    (edges : w924574) (Q : w653334 k d n) (u : w514595 k (d + 2) n) :
    ∀ᶠ u' in 𝓝 u, w891620 (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u') := by
  have w649264 := w265778.w246779.w649264
  have w519863 : ∀ᶠ u' in 𝓝 u, ∀ i v, v380217 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) =
      v380217 (Q.ε' u) v (gen i) :=
    eventually_all.2 fun i => w109592 w649264 w265778.w972456 w265778.w677087 edges Q u i
  have w139471 : ∀ᶠ u' in 𝓝 u, ∀ p, (Q.ε' u p).IsDiag → ∀ v ∈ Q.ε' u p,
      v809484 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen p)) ≠ 1 := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : p ∈ range (Q.m u)
    · obtain ⟨i, rfl⟩ := hp
      obtain ⟨v0, w961853, he⟩ := (Q.point u i).2
      filter_upwards [w736455 w649264 vertex edges Q u i v0 w961853] with u' hu' _ v w573381
      rw [he, Sym2.mem_iff, or_self] at w573381
      rw [w573381]
      exact hu'
    · refine Eventually.of_forall fun _ hd => absurd ((Q.cover u p).1 fun hj => ?_) hp
      obtain ⟨i, rfl⟩ := hj
      rw [((Q.extend u).1 i).1] at hd
      exact ((Q.extend u).1 i).2 hd
  filter_upwards [w519863, w139471] with u' h1 h2
  refine w778486.w500294 (d + n) (Fin k) (Q.ε' u) _ _ (Q.ε' u') (Q.R'.lift _ _) (fun v i => ?_) h2
  rw [h1 i v, ((w649264 (d + n) (Fin k) (Q.ε' u) v).2.2.2.1 i).1]

private theorem w505058 (carry : w108579) (Q : w653334 k d n)
    (w305471 : ∀ u, ∀ᶠ u' in 𝓝 u, w891620 (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u'))
    (x : ℝ → w514595 k (d + 2) n) (φ : MulAut (Order.v895175 (d + n + 2))) (hx : Continuous x)
    (hφ : w750543 Q.R'.K (Q.all ∘ x) φ) : w891620 φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi))) := by
  obtain ⟨f, hf, w029106, hf2⟩ := hφ
  have L := carry (d + n) (Fin k)
  have w040689 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R'.K (Q.all (x θ)) (Q.all (x θ')) * f θ ∧
      w891620 (Q.R'.K (Q.all (x θ)) (Q.all (x θ'))) (Q.ε' (x θ)) (Q.ε' (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (w305471 (x θ)))
  set A := {θ : ℝ | w891620 (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} with hA
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [w040689 θ] with θ' ⟨h1, h2⟩
    show w891620 _ _ _
    rw [h1]
    exact ((L _).2.1 _ _ hθ).2.1 _ _ h2
  have hclosed : IsClosed A := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [w040689 θ] with θ' ⟨h1, h2⟩ w425588
    apply hθ
    have h3 := ((L _).2.1 _ _ h2).1
    have h4 := ((L _).2.1 _ _ w425588).2.1 _ _ h3
    show w891620 _ _ _
    rwa [h1, inv_mul_cancel_left] at h4)
  have h0 : (0 : ℝ) ∈ A := by
    show w891620 _ _ _
    rw [w029106]
    exact (L _).1
  have h2π : 2 * Real.pi ∈ A := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩).symm ▸ mem_univ _
  rw [← hf2]
  exact h2π

theorem w887539 : w295796 := by
  intro w265778 w778486 vertex edges k d n Q
  have w305471 := fun u => w574539 w265778 w778486 vertex edges Q u
  exact ⟨w305471, w505058 w265778.w246779.carry Q w305471⟩

end w439130.w705092.w494574.w561867
