import P.M96740

noncomputable section

open Set Filter Topology Metric Equiv

namespace w439130.w705092.w823593
open w439130.w705092.Order w439130.w705092.v256363

private theorem w900905 {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs w890153 => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, w890153⟩

private theorem w716962 {d : ℕ} {P : Finset (Fin d)} {i : Fin d} (hP : ∀ j ∈ P, j < i) :
    v394181 (insert i P) = v394181 P * gen i := by
  have key : ∀ l : List (Fin d), l.Pairwise (· < ·) → i ∈ l →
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
  rw [key _ (List.pairwise_lt_finRange d) (List.mem_finRange i)]
  simp

private theorem w279717 (w649264 : w014962) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (d + 2) → Sym2 V} {g g' h h' : Order.v895175 (d + 2)} (hg : ∀ v, v380217 ε' v g' = v380217 ε v g)
    (hh : ∀ v, v380217 ε' v h' = v380217 ε v h) (v : V) : v380217 ε' v (g'⁻¹ * h') = v380217 ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (d + 2) → Sym2 V) w g h, v380217 e w (g * h) = v380217 e (v380217 e w g) h :=
    fun e w g h => (((w649264 d V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (d + 2) → Sym2 V) w, v380217 e w 1 = w := fun e w => (w649264 d V e w).2.1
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

private theorem w826196 (cross : w348369) {k d : ℕ} (Q : w032377 k (d + 2))
    (u : w767388 k (d + 2)) {a b h : ℝ} (hadm : w668408 u.1 a b h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, v380217 (Q.ε u') v (Q.R.K u.v717013 u'.v717013
      (v394181 (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))) =
      v380217 (Q.ε u) v (v394181 (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  set box : Set ℂ := {T | T.re ∈ Ioo a b ∧ T.im < h} with w046396
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P := Q.R.at u box with hP
  have w096296 : ∀ (w : w767388 k (d + 2)) j, j ∈ Q.R.at w box ↔ Q.R.y w.v717013 j ∈ box := by
    intro w j
    simp [v352400.at]
  have w373821 : ∀ j, ¬(u.1.F (Q.R.y u.v717013 j)).Separable := (Q.edges u).2.1
  have hoff : ∀ j, Q.R.y u.v717013 j ∉ box → Q.R.y u.v717013 j ∈ out := by
    intro j hj
    set T := Q.R.y u.v717013 j with hT
    have w553500 : T.re ≠ a := by
      intro he
      apply w373821 j
      have hr : (u.1.F ⟨a, T.im⟩).Separable := (hadm.2.1 T.im).1
      rwa [show (⟨a, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    have w789912 : T.re ≠ b := by
      intro he
      apply w373821 j
      have hr : (u.1.F ⟨b, T.im⟩).Separable := (hadm.2.1 T.im).2
      rwa [show (⟨b, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    simp only [w046396, hout, mem_ofPred_eq, mem_union, mem_Ioo, not_and, not_lt] at hj ⊢
    by_cases h1 : T.re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < T.re
    · exact Or.inl (Or.inr h2)
    have w660186 : a < T.re ∧ T.re < b := ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm w553500),
      lt_of_le_of_ne (not_lt.1 h2) w789912⟩
    have w112154 : T.im ≠ h := by
      intro he
      apply w373821 j
      have hr : (u.1.F ⟨T.re, h⟩).Separable := hadm.2.2 T.re ⟨w660186.1.le, w660186.2.le⟩
      rwa [show (⟨T.re, h⟩ : ℂ) = T from Complex.ext rfl he.symm] at hr
    exact Or.inr (lt_of_le_of_ne (hj w660186) (Ne.symm w112154))
  have hdisj : ∀ T ∈ out, T ∉ box := by
    intro T hT hT'
    simp only [w046396, hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have hbo : IsOpen box :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have w882716 : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have w585416 : Continuous fun w : w767388 k (d + 2) => w.v717013 :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have ht : ∀ p, Tendsto (fun w : w767388 k (d + 2) => Q.R.y w.v717013 (Q.R.π u.v717013 w.v717013 p)) (𝓝 u)
      (𝓝 (Q.R.y u.v717013 p)) := fun p => (Q.R.w305471 u.v717013 p).comp (w585416.tendsto u)
  have w926895 : ∀ᶠ w in 𝓝 u, ∀ p, (Q.R.y u.v717013 p ∈ box → Q.R.y w.v717013 (Q.R.π u.v717013 w.v717013 p) ∈ box) ∧
      (Q.R.y u.v717013 p ∈ out → Q.R.y w.v717013 (Q.R.π u.v717013 w.v717013 p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : Q.R.y u.v717013 p ∈ box
      · exact ((ht p).eventually_mem (hbo.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : Q.R.y u.v717013 p ∈ out
      · exact ((ht p).eventually_mem (w882716.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R.y u.v717013 q).re < (Q.R.y u.v717013 p).re →
      (Q.R.y w.v717013 (Q.R.π u.v717013 w.v717013 q)).re < (Q.R.y w.v717013 (Q.R.π u.v717013 w.v717013 p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R.y u.v717013 q).re < (Q.R.y u.v717013 p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have w209888 := (continuous_subtype_val.tendsto u).eventually
    ((cross k (d + 2) Q.S u.1 a b h Q.pos hadm).2.2)
  filter_upwards [w926895, E2, w209888] with w h1 h2 h3 v
  have hat : Q.R.at w box = P.map (Q.R.π u.v717013 w.v717013).toEmbedding := by
    ext j
    rw [w096296, Finset.mem_map_equiv, hP, w096296]
    have hj : j = Q.R.π u.v717013 w.v717013 ((Q.R.π u.v717013 w.v717013).symm j) := (Equiv.apply_symm_apply _ j).symm
    constructor
    · intro hw
      by_contra hp
      have w454521 := (h1 _).2 (hoff _ hp)
      rw [← hj] at w454521
      exact hdisj _ w454521 hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have w800715 : Q.R.K u.v717013 w.v717013 (v394181 P) =
      v394181 (P.map (Q.R.π u.v717013 w.v717013).toEmbedding) := by
    refine Q.R.low _ _ P fun p hp q hq hqp => (Q.R.sorted w.v717013).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have w371607 := (Q.R.sorted u.v717013).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 w371607 with w795422 | ⟨w795422, w588651⟩
    · exact w795422
    · exfalso
      apply hq
      rw [hP, w096296] at hp ⊢
      simp only [w046396, mem_ofPred_eq] at hp ⊢
      simp only at w795422 w588651
      exact ⟨w795422 ▸ hp.1, lt_trans w588651 hp.2⟩
  calc v380217 (Q.ε w) v (Q.R.K u.v717013 w.v717013 (v394181 P))
      = v380217 (Q.ε w) v (v394181 (Q.R.at w box)) := by rw [w800715, hat]
    _ = Q.S.M w.1 a b h v := ((Q.edges w).2.2 a b h v h3.1).symm
    _ = Q.S.M u.1 a b h v := by rw [h3.2]
    _ = v380217 (Q.ε u) v (v394181 P) := (Q.edges u).2.2 a b h v hadm

private theorem w109592 (path : w958735) (w284285 : w734492) (cross : w348369)
    {k d : ℕ} (Q : w032377 k (d + 2)) (u : w767388 k (d + 2)) (i : Fin (d + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, v380217 (Q.ε u') v (Q.R.K u.v717013 u'.v717013 (gen i)) = v380217 (Q.ε u) v (gen i) := by
  have w512847 : {T : ℂ | ¬(u.1.F T).Separable}.Finite := ((w284285 k (d + 2) Q.pos).2.2 u.1).2.1
  have w687878 : ∀ j, ¬(u.1.F (Q.R.y u.v717013 j)).Separable := (Q.edges u).2.1
  have hinj : Function.Injective (Q.R.y u.v717013) := fun j j' e =>
    (Q.R.sorted u.v717013).injective (by simp only [e])
  have mem : ∀ (O : Set ℂ) j, j ∈ Q.R.at u O ↔ Q.R.y u.v717013 j ∈ O := by
    intro O j
    simp [v352400.at]
  set c := (Q.R.y u.v717013 i).re with hc
  set e := (Q.R.y u.v717013 i).im with he
  obtain ⟨δ, hδ, w328243⟩ := w900905 (w512847.image Complex.re) c
  obtain ⟨η, hη, w427851⟩ := w900905 (w512847.image Complex.im) e
  have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra w713276
    have h1 := w328243 T.re ⟨T, hT, rfl⟩ w713276
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → w668408 u.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh w713276
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ hT ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ hT ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      have := w427851 h ⟨⟨x, h⟩, hT, rfl⟩ w713276
      linarith
  have w160042 := hadm (e - η / 2) (by rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have A1 := hadm (e + η / 2) (by rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have w795422 : ∀ j, (Q.R.y u.v717013 j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (Q.R.y u.v717013 j).re = c :=
    fun j hj => hcol _ (w687878 j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}, j < i := by
    intro j hj
    rw [mem] at hj
    apply (Q.R.sorted u.v717013).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨w795422 j hj.1, by simp only; linarith [hj.2]⟩)
  have w627888 : Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2} =
      insert i (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}) := by
    ext j
    rw [Finset.mem_insert, mem, mem]
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (Q.R.y u.v717013 j).im = e
      · exact Or.inl (hinj (Complex.ext (w795422 j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra w112245
        have h1 := w427851 _ ⟨_, w687878 j, rfl⟩ hji
        have h2 : |(Q.R.y u.v717013 j).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
        linarith
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (v394181 (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}))⁻¹ *
      v394181 (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2}) := by
    rw [w627888, w716962 hlt, inv_mul_cancel_left]
  filter_upwards [w826196 cross Q u w160042, w826196 cross Q u A1] with w h0 h1 v
  rw [hgen, map_mul, map_inv]
  exact w279717 path.w649264 h0 h1 v

private theorem w574539 (path : w958735) (w284285 : w734492) (cross : w348369)
    {k d : ℕ} (Q : w032377 k (d + 2)) (u : w767388 k (d + 2)) :
    ∀ᶠ u' in 𝓝 u, w891620 (Q.R.K u.v717013 u'.v717013) (Q.ε u) (Q.ε u') := by
  have w264725 : ∀ᶠ u' in 𝓝 u, ∀ i v, v380217 (Q.ε u') v (Q.R.K u.v717013 u'.v717013 (gen i)) =
      v380217 (Q.ε u) v (gen i) := eventually_all.2 fun i => w109592 path w284285 cross Q u i
  filter_upwards [w264725] with u' hu'
  refine path.lift d (Fin k) (Q.ε u) _ _ _ (Q.R.lift _ _) (Q.edges u).1.1 fun v i => ?_
  rw [hu' i v, ((path.w649264 d (Fin k) (Q.ε u) v).2.2.2.1 i).1]

private theorem w505058 (carry : w108579) {k d : ℕ} (Q : w032377 k (d + 2))
    (w305471 : ∀ u, ∀ᶠ u' in 𝓝 u, w891620 (Q.R.K u.v717013 u'.v717013) (Q.ε u) (Q.ε u'))
    (x : ℝ → w767388 k (d + 2)) (φ : MulAut (Order.v895175 (d + 2))) (hx : Continuous x)
    (hφ : w750543 Q.R.K (fun θ => (x θ).v717013) φ) : w891620 φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi))) := by
  obtain ⟨f, hf, w029106, hf2⟩ := hφ
  have L := carry d (Fin k)
  have w040689 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R.K (x θ).v717013 (x θ').v717013 * f θ ∧
      w891620 (Q.R.K (x θ).v717013 (x θ').v717013) (Q.ε (x θ)) (Q.ε (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (w305471 (x θ)))
  set A := {θ : ℝ | w891620 (f θ) (Q.ε (x 0)) (Q.ε (x θ))} with hA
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

theorem w068649 : w381828 := by
  intro path w284285 cross k d Q
  exact ⟨w574539 path w284285 cross Q,
    w505058 path.carry Q (w574539 path w284285 cross Q)⟩

end w439130.w705092.w823593
