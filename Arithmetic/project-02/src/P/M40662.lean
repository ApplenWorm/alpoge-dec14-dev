import P.M96740

noncomputable section

open Set Filter Topology Equiv

namespace w439130.w705092.w823593
open _root_.w439130.w705092.Order _root_.w439130.w705092.v256363

private theorem w443845 {k : ℕ} (τ : Perm (Fin k))
    (h : Nat.card (Quot fun v w => τ v = w) = k) : τ = 1 := by
  classical
  let _ : Fintype (Quot fun v w : Fin k => τ v = w) := Fintype.ofFinite _
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Quot fun v w : Fin k => τ v = w)))
    (fun v _ => Quot.mk _ v) (fun _ _ => Finset.mem_univ _)
    (fun c _ => by obtain ⟨v, rfl⟩ := Quot.exists_rep c; exact ⟨v, Finset.mem_univ _, rfl⟩)
    (by
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card]
      omega)
  exact Equiv.ext fun v => (hinj (Finset.mem_univ (τ v)) (Finset.mem_univ v)
    (Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := v) (b := τ v) rfl))).trans (Perm.one_apply v).symm

private theorem w065727 {k : ℕ} (τ : Perm (Fin k))
    (h : Nat.card (Quot fun v w => τ v = w) + 1 = k) : ∃ p q, p ≠ q ∧ τ = swap p q := by
  classical
  let _ : Fintype (Quot fun v w : Fin k => τ v = w) := Fintype.ofFinite _
  obtain ⟨p, hp⟩ : ∃ p, τ p ≠ p := by
    by_contra w713276
    push Not at w713276
    have hbij : Function.Bijective (Quot.mk (fun v w : Fin k => τ v = w)) := by
      refine ⟨fun v w hvw => ?_, Quot.mk_surjective⟩
      have hgen := Quot.eqvGen_exact hvw
      clear hvw
      induction hgen with
      | rel x y hxy => rw [← hxy, w713276]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have := Nat.card_eq_of_bijective _ hbij
    rw [Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at this
    omega
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := Finset.univ.erase p)
    (t := (Finset.univ : Finset (Quot fun v w : Fin k => τ v = w)))
    (fun v _ => Quot.mk _ v) (fun _ _ => Finset.mem_univ _)
    (fun c _ => by
      obtain ⟨v, rfl⟩ := Quot.exists_rep c
      by_cases w573381 : v = p
      · subst w573381
        exact ⟨τ v, Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩,
          Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := v) (b := τ v) rfl)⟩
      · exact ⟨v, Finset.mem_erase.2 ⟨w573381, Finset.mem_univ _⟩, rfl⟩)
    (by
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [← Nat.card_eq_fintype_card]
      omega)
  have hfix : ∀ w, w ≠ p → τ w ≠ p → τ w = w := fun w hw w351924 =>
    hinj (Finset.mem_erase.2 ⟨w351924, Finset.mem_univ _⟩) (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩)
      (Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := w) (b := τ w) rfl))
  have hq : τ (τ p) = p := by
    by_contra w713276
    exact hp (τ.injective (hfix (τ p) hp w713276))
  refine ⟨p, τ p, hp.symm, Equiv.ext fun w => ?_⟩
  by_cases hw₁ : w = p
  · subst hw₁
    rw [swap_apply_left]
  by_cases hw₂ : w = τ p
  · subst hw₂
    rw [hq, swap_apply_right]
  rw [swap_apply_of_ne_of_ne hw₁ hw₂]
  exact hfix w hw₁ fun w351924 => hw₂ (τ.injective (w351924.trans hq.symm))

private theorem w007655 {n : ℕ} (P : Finset (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) (hm : ∀ i, i ∈ l ↔ i ∈ P) : v394181 P = v333374 l := by
  unfold v394181
  congr 1
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl _))
    ((List.pairwise_lt_finRange n).filter _) hl ?_
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (hl.imp ne_of_lt)]
  intro a
  simp [hm]

private theorem w778200 {n : ℕ} (l₁ l₂ : List (Fin n)) : v333374 (l₁ ++ l₂) = v333374 l₁ * v333374 l₂ := by
  simp [v333374]

private theorem w035396 {n : ℕ} (P Q : Finset (Fin n)) (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    v394181 (P ∪ Q) = v394181 P * v394181 Q := by
  rw [w007655 (P ∪ Q) ((List.finRange n).filter (· ∈ P) ++ (List.finRange n).filter (· ∈ Q)),
    w778200]
  · rfl
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange n).filter _, (List.pairwise_lt_finRange n).filter _, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact h a ha.2 b hb.2
  · intro i
    simp

private theorem w302452 {n : ℕ} : v394181 (∅ : Finset (Fin n)) = 1 := by
  exact w007655 ∅ [] List.Pairwise.nil (by simp)

private theorem w671930 {n : ℕ} (i : Fin n) : v394181 {i} = gen i := by
  rw [w007655 {i} [i] (List.pairwise_singleton _ _) (by simp)]
  simp [v333374]

private def w603054 {k d : ℕ} (u : w209440 k d) (β : ℂ) (a b h h' : ℝ) : Prop :=
  β.re ∈ Ioo a b ∧ β.im ∈ Ioo h h' ∧ ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → w799124 u x t

private theorem w819454 (F : Set ℝ) (hF : F.Finite) (x : ℝ) :
    ∃ δ > 0, ∀ y ∈ F, |y - x| < δ → y = x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hF.sdiff (t := {x})).isClosed.isOpen_compl x (by simp)
  refine ⟨δ, hδ, fun y hy hyx => ?_⟩
  by_contra w713276
  exact hball (by simpa [Real.dist_eq] using hyx) ⟨hy, w713276⟩

private theorem w553794 {k d : ℕ} {u : w209440 k d} {β : ℂ} {m n : ℕ} (hm : u.w744116 β m)
    (hn : u.w744116 β n) : m = n := by
  unfold w209440.w744116 at hm hn
  obtain ⟨r, hr1, w367731⟩ := (hm.and hn).exists
  exact hr1.symm.trans w367731

private theorem w257634 {k d : ℕ} (hC : w348369) (hk : 0 < k) (S : Frame k d) (u : w209440 k d)
    {a b h : ℝ} (hadm : w668408 u a b h) (w559697 : ∀ T : ℂ, ¬(u.F T).Separable → T.re ∈ Icc a b → h < T.im) :
    S.M u a b h = 1 := by
  obtain ⟨g, hg, hgh⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have hreg : ∀ x ∈ Icc a b, ∀ t ≤ h, w799124 u x t := by
    intro x hx t ht
    by_contra hs
    exact absurd (w559697 ⟨x, t⟩ hs hx) (not_lt.2 ht)
  have w514966 : w668408 u a b g := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx g hgh⟩
  rw [(hC k d S u a b g hk w514966).2.1 h hgh (fun x hx t ht => hreg x hx t ht.2)]
  exact hg a b w514966

private theorem w788076 {k d : ℕ} (u : w209440 k d) (hfin : {T | ¬(u.F T).Separable}.Finite) (β : ℂ) :
    ∃ a b h h', w603054 u β a b h h' := by
  obtain ⟨δ₁, hδ₁, hg₁⟩ := w819454 (Complex.re '' {T | ¬(u.F T).Separable}) (hfin.image _) β.re
  obtain ⟨δ₂, hδ₂, hg₂⟩ := w819454 (Complex.im '' ({T | ¬(u.F T).Separable} ∩ {T | T.re = β.re}))
    ((hfin.inter_of_left _).image _) β.im
  refine ⟨β.re - δ₁ / 2, β.re + δ₁ / 2, β.im - δ₂ / 2, β.im + δ₂ / 2,
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩⟩
  intro x hx t ht
  by_contra hs
  have hxr : x = β.re :=
    hg₁ x ⟨⟨x, t⟩, hs, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  rcases ht with w713276 | ⟨ht, htne⟩
  · exact w713276 hxr
  · exact htne (hg₂ t ⟨⟨x, t⟩, ⟨hs, hxr⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))

private theorem w607960 {k d : ℕ} {u : w209440 k d} {β : ℂ} {a b h h' : ℝ} (hi : w603054 u β a b h h')
    {x t : ℝ} (hx : x ∈ Icc a b) (ht : t ∈ Icc h h') (w713276 : t ≠ β.im) : w799124 u x t :=
  hi.2.2 x hx t (by
    by_cases hxr : x = β.re
    · exact Or.inr ⟨ht, w713276⟩
    · exact Or.inl hxr)

private theorem w976841 {k d : ℕ} {u : w209440 k d} {β : ℂ} {a b h h' : ℝ} (hi : w603054 u β a b h h')
    {c c' t : ℝ} (hc : c ∈ Icc a b) (hc' : c' ∈ Icc a b) (hcc : c ≤ c') (w652731 : c ≠ β.re) (w695269 : c' ≠ β.re)
    (ht : t ∈ Icc h h') (w713276 : t ≠ β.im) : w668408 u c c' t :=
  ⟨hcc, fun s => ⟨hi.2.2 c hc s (Or.inl w652731), hi.2.2 c' hc' s (Or.inl w695269)⟩,
    fun x hx => w607960 (x := x) hi ⟨hc.1.trans hx.1, hx.2.trans hc'.2⟩ ht w713276⟩

private theorem w765695 {k d : ℕ} (hC : w348369) (hk : 0 < k) (S : Frame k d) (u : w209440 k d)
    {β : ℂ} {a b h h' a' b' g g' : ℝ} (hi : w603054 u β a b h h') (hi' : w603054 u β a' b' g g')
    (ha : a ≤ a') (hb : b' ≤ b) (hh : h ≤ g) (hh' : g' ≤ h') :
    S.M u a b h' * (S.M u a b h)⁻¹ = S.M u a' b' g' * (S.M u a' b' g)⁻¹ := by
  have hA : a ∈ Icc a b := ⟨le_rfl, by linarith [hi.1.1, hi.1.2]⟩
  have hB : b ∈ Icc a b := ⟨by linarith [hi.1.1, hi.1.2], le_rfl⟩
  have hA' : a' ∈ Icc a b := ⟨ha, by linarith [hi'.1.1, hi'.1.2]⟩
  have hB' : b' ∈ Icc a b := ⟨by linarith [hi'.1.1, hi'.1.2], hb⟩
  have hg : g ∈ Icc h h' := ⟨hh, by linarith [hi'.2.1.1, hi'.2.1.2]⟩
  have hg' : g' ∈ Icc h h' := ⟨by linarith [hi'.2.1.1, hi'.2.1.2], hh'⟩
  have hv₁ : S.M u a b g = S.M u a b h :=
    (hC k d S u a b h hk (w976841 hi hA hB hA.2 hi.1.1.ne hi.1.2.ne'
      ⟨le_rfl, by linarith [hi.2.1.1, hi.2.1.2]⟩ hi.2.1.1.ne)).2.1 g hh
      (fun x hx t ht => w607960 hi hx ⟨ht.1, ht.2.trans hg.2⟩ (lt_of_le_of_lt ht.2 hi'.2.1.1).ne)
  have hv₂ : S.M u a b h' = S.M u a b g' :=
    (hC k d S u a b g' hk (w976841 hi hA hB hA.2 hi.1.1.ne hi.1.2.ne' hg'
      hi'.2.1.2.ne')).2.1 h' hh'
      (fun x hx t ht => w607960 hi hx ⟨hg'.1.trans ht.1, ht.2⟩ (lt_of_lt_of_le hi'.2.1.2 ht.1).ne')
  have hcomp : ∀ t ∈ Icc h h', t ≠ β.im → S.M u a b t = S.M u a' b' t := by
    intro t ht w713276
    have hab' : a' ≤ b' := by linarith [hi'.1.1, hi'.1.2]
    have e₁ := (hC k d S u a a' t hk (w976841 hi hA hA' ha hi.1.1.ne hi'.1.1.ne ht w713276)).1 b'
      (w976841 hi hA' hB' hab' hi'.1.1.ne hi'.1.2.ne' ht w713276)
    have e₂ := (hC k d S u a b' t hk (w976841 hi hA hB' (ha.trans hab') hi.1.1.ne hi'.1.2.ne' ht w713276)).1 b
      (w976841 hi hB' hB hb hi'.1.2.ne' hi.1.2.ne' ht w713276)
    have o₁ : S.M u a a' t = 1 :=
      w257634 hC hk S u (w976841 hi hA hA' ha hi.1.1.ne hi'.1.1.ne ht w713276)
        fun T hs hT => absurd (hi.2.2 T.re ⟨hT.1, hT.2.trans hA'.2⟩ T.im
          (Or.inl (lt_of_le_of_lt hT.2 hi'.1.1).ne)) hs
    have o₂ : S.M u b' b t = 1 :=
      w257634 hC hk S u (w976841 hi hB' hB hb hi'.1.2.ne' hi.1.2.ne' ht w713276)
        fun T hs hT => absurd (hi.2.2 T.re ⟨hB'.1.trans hT.1, hT.2⟩ T.im
          (Or.inl (lt_of_lt_of_le hi'.1.2 hT.1).ne')) hs
    rw [e₂, e₁, o₁, o₂, one_mul, mul_one]
  rw [hv₂, ← hv₁, hcomp g hg hi'.2.1.1.ne, hcomp g' hg' hi'.2.1.2.ne']

private theorem w808016 {k d : ℕ} (hC : w348369) (hk : 0 < k) (S : Frame k d) (u : w209440 k d)
    {β : ℂ} {a b h h' a₂ b₂ h₂ h₂' : ℝ} (hi₁ : w603054 u β a b h h') (hi₂ : w603054 u β a₂ b₂ h₂ h₂') :
    S.M u a b h' * (S.M u a b h)⁻¹ = S.M u a₂ b₂ h₂' * (S.M u a₂ b₂ h₂)⁻¹ := by
  have hi₃ : w603054 u β (max a a₂) (min b b₂) (max h h₂) (min h' h₂') := by
    refine ⟨⟨max_lt hi₁.1.1 hi₂.1.1, lt_min hi₁.1.2 hi₂.1.2⟩, ⟨max_lt hi₁.2.1.1 hi₂.2.1.1,
      lt_min hi₁.2.1.2 hi₂.2.1.2⟩, fun x hx t ht => hi₁.2.2 x ⟨(le_max_left _ _).trans hx.1,
        hx.2.trans (min_le_left _ _)⟩ t ?_⟩
    rcases ht with w713276 | ⟨ht, htne⟩
    · exact Or.inl w713276
    · exact Or.inr ⟨⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩, htne⟩
  rw [w765695 hC hk S u hi₁ hi₃ (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (min_le_left _ _),
    w765695 hC hk S u hi₂ hi₃ (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
      (min_le_right _ _)]

private theorem w513563 {k d : ℕ} (hW : w014962) (hC : w348369) (hk : 0 < k) (R : v352400 (d + 2))
    (S : Frame k (d + 2)) (u : w767388 k (d + 2)) (ε : Fin (d + 2) → Sym2 (Fin k))
    (w432456 : ∀ i, ¬(u.1.F (R.y u.v717013 i)).Separable)
    (hε : ∀ i a b h h', w603054 u.1 (R.y u.v717013 i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = v388146 (ε i))
    (w313712 : ∀ β : ℂ, (∀ i, β ≠ R.y u.v717013 i) → ∀ a b h h', w603054 u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1)
    (hfin : {T | ¬(u.1.F T).Separable}.Finite) {a b x h : ℝ} (hadm : w668408 u.1 a b h) (hx : x ∈ Ioo a b)
    (hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc a b → T.re = x) (v : Fin k) :
    S.M u.1 a b h v = v380217 ε v (v394181 (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  have w222563 : ∀ w, v380217 ε w 1 = w := fun w => (hW d (Fin k) ε w).2.1
  have w887213 : ∀ w g g', v380217 ε w (g * g') = v380217 ε (v380217 ε w g) g' :=
    fun w g g' => (((hW d (Fin k) ε w).2.2.2.2 g).1 g').1
  have w237458 : ∀ w i, v380217 ε w (gen i) = v388146 (ε i) w := fun w i => ((hW d (Fin k) ε w).2.2.2.1 i).1
  have hinj : Function.Injective (R.y u.v717013) := fun i j hij =>
    (R.sorted u.v717013).injective (by simp [hij])
  have hlt : ∀ i j, (R.y u.v717013 i).re = (R.y u.v717013 j).re → (R.y u.v717013 i).im < (R.y u.v717013 j).im →
      i < j := fun i j w795422 w588651 =>
    (R.sorted u.v717013).lt_iff_lt.1 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨w795422, w588651⟩))
  have hmem : ∀ i (O : Set ℂ), i ∈ R.at u O ↔ R.y u.v717013 i ∈ O := fun i O => by simp [v352400.at]
  have w509122 : ∀ T : ℂ, w799124 u.1 T.re T.im ↔ (u.1.F T).Separable := fun T => by
    simp only [w799124, Complex.eta]
  have w421558 : ∀ i, (R.y u.v717013 i).re ∈ Ioo a b → (R.y u.v717013 i).re = x :=
    fun i hi => hcol _ (w432456 i) (Ioo_subset_Icc_self hi)
  suffices H : ∀ n : ℕ, ∀ h : ℝ, w668408 u.1 a b h →
      {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h}.ncard = n →
      ∀ v, S.M u.1 a b h v = v380217 ε v (v394181 (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) from
    H _ h hadm rfl v
  intro n
  induction n with
  | zero =>
    intro h hadm hn v
    have w867445 : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h}.Finite := hfin.subset fun T hT => hT.1
    have hemp := (Set.ncard_eq_zero w867445).1 hn
    have hnot : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re = x → ¬T.im < h := fun T hT hx' w588651 => by
      have : T ∈ {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h} := ⟨hT, hx', w588651⟩
      rw [hemp] at this
      exact this
    have w559697 : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc a b → h < T.im := by
      intro T hT w795422
      have hx' := hcol T hT w795422
      rcases lt_trichotomy T.im h with hl | he | hg
      · exact absurd hl (hnot T hT hx')
      · have hr := hadm.2.2 T.re w795422
        rw [← he, w509122] at hr
        exact absurd hr hT
      · exact hg
    rw [w257634 hC hk S u.1 hadm w559697]
    have hP : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = ∅ := by
      ext i
      simp only [hmem, Finset.notMem_empty, iff_false, mem_ofPred_eq, not_and]
      exact fun hi => hnot _ (w432456 i) (w421558 i hi)
    rw [hP, w302452, w222563]
    rfl
  | succ n ih =>
    intro h hadm hn v
    set C := {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h} with w517777
    have w867445 : C.Finite := hfin.subset fun T hT => hT.1
    have w166251 : C.Nonempty := by
      rw [← Set.ncard_pos w867445, hn]
      omega
    obtain ⟨β, w670316, w539980⟩ := w867445.toFinset.exists_max_image Complex.im (by simpa using w166251)
    rw [Set.Finite.mem_toFinset] at w670316
    have w776960 : ∀ T ∈ C, T.im ≤ β.im := fun T hT => w539980 T (by simpa using hT)
    obtain ⟨w761064, w902298, w909999⟩ := w670316
    obtain ⟨δ, hδ, w328243⟩ := w819454 (Complex.im '' {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x})
      ((hfin.subset fun T hT => hT.1).image _) β.im
    set g := β.im - δ / 2 with hg
    have w312361 : g < β.im := by linarith
    have hbelow : ∀ T ∈ C, T ≠ β → T.im < g := by
      intro T hT w713276
      by_contra w112245
      push Not at w112245
      have hle := w776960 T hT
      have heq : T.im = β.im := w328243 _ ⟨T, ⟨hT.1, hT.2.1⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
      exact w713276 (Complex.ext (by rw [hT.2.1, w902298]) heq)
    have hiso : w603054 u.1 β a b g h := by
      refine ⟨by rw [w902298]; exact hx, ⟨w312361, w909999⟩, fun x' hx' t ht => ?_⟩
      by_contra hs
      have hs' : ¬(u.1.F ⟨x', t⟩).Separable := hs
      have hxx : x' = x := hcol ⟨x', t⟩ hs' hx'
      rcases ht with ht | ⟨⟨w111155, w125360⟩, w959106⟩
      · exact ht (hxx.trans w902298.symm)
      · rcases w125360.lt_or_eq with w125360 | w125360
        · have w807069 : (⟨x', t⟩ : ℂ) ∈ C := ⟨hs', hxx, w125360⟩
          have := hbelow _ w807069 (fun he => w959106 (by rw [← he]; rfl))
          exact absurd w111155 (not_le.2 this)
        · subst w125360
          exact hs (hadm.2.2 x' hx')
    have w117666 : w668408 u.1 a b g := by
      refine ⟨hadm.1, hadm.2.1, fun x' hx' => ?_⟩
      by_contra hs
      have hs' : ¬(u.1.F ⟨x', g⟩).Separable := hs
      have hxx : x' = x := hcol ⟨x', g⟩ hs' hx'
      have := w328243 g ⟨⟨x', g⟩, ⟨hs', hxx⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
      linarith
    have w376090 : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < g} = C \ {β} := by
      ext T
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, w517777]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2, by linarith⟩, fun he => by rw [he] at h3; linarith⟩
      · rintro ⟨hT, w713276⟩
        exact ⟨hT.1, hT.2.1, hbelow T hT w713276⟩
    have hng : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < g}.ncard = n := by
      rw [w376090, Set.ncard_sdiff_singleton_of_mem (show β ∈ C from ⟨w761064, w902298, w909999⟩), hn]
      simp
    have w997838 := ih g w117666 hng
    have w527116 : S.M u.1 a b h = (S.M u.1 a b h * (S.M u.1 a b g)⁻¹) * S.M u.1 a b g :=
      (inv_mul_cancel_right _ _).symm
    have hsplit : ∀ j, R.y u.v717013 j ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} ↔
        R.y u.v717013 j ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < g} ∨ R.y u.v717013 j = β := by
      intro j
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨w795422, w588651⟩
        by_cases hj : R.y u.v717013 j = β
        · exact Or.inr hj
        · exact Or.inl ⟨w795422, hbelow _ ⟨w432456 j, w421558 j w795422, w588651⟩ hj⟩
      · rintro (⟨w795422, w588651⟩ | hj)
        · exact ⟨w795422, by linarith⟩
        · rw [hj, w902298]
          exact ⟨hx, w909999⟩
    by_cases w339873 : ∃ i, β = R.y u.v717013 i
    · obtain ⟨i, hi⟩ := w339873
      have hτ := hε i a b g h (hi ▸ hiso)
      have w627885 : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} =
          R.at u {T | T.re ∈ Ioo a b ∧ T.im < g} ∪ {i} := by
        ext j
        rw [Finset.mem_union, Finset.mem_singleton, hmem, hmem, hsplit, hi]
        exact or_congr Iff.rfl hinj.eq_iff
      have w472461 : ∀ p ∈ R.at u {T | T.re ∈ Ioo a b ∧ T.im < g}, ∀ q ∈ ({i} : Finset (Fin (d + 2))), p < q := by
        intro p hp q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        rw [hmem] at hp
        apply hlt
        · rw [w421558 p hp.1, ← hi, w902298]
        · rw [← hi]
          linarith [hp.2]
      rw [w527116, Perm.mul_apply, hτ, w997838, w627885, w035396 _ _ w472461, w671930, w887213, w237458]
    · push Not at w339873
      have hτ := w313712 β w339873 a b g h hiso
      have w627885 : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = R.at u {T | T.re ∈ Ioo a b ∧ T.im < g} := by
        ext j
        rw [hmem, hmem, hsplit]
        exact or_iff_left (fun hj => w339873 j hj.symm)
      rw [w527116, hτ, one_mul, w997838, w627885]

private theorem w973057 {k d : ℕ} (hW : w014962) (hC : w348369) (hk : 0 < k) (R : v352400 (d + 2))
    (S : Frame k (d + 2)) (u : w767388 k (d + 2)) (ε : Fin (d + 2) → Sym2 (Fin k))
    (w432456 : ∀ i, ¬(u.1.F (R.y u.v717013 i)).Separable)
    (hε : ∀ i a b h h', w603054 u.1 (R.y u.v717013 i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = v388146 (ε i))
    (w313712 : ∀ β : ℂ, (∀ i, β ≠ R.y u.v717013 i) → ∀ a b h h', w603054 u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1)
    (hfin : {T | ¬(u.1.F T).Separable}.Finite) {a b h : ℝ} (hadm : w668408 u.1 a b h) (v : Fin k) :
    S.M u.1 a b h v = v380217 ε v (v394181 (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  have w217862 : ∀ T : ℂ, ¬(u.1.F T).Separable → ∀ x t : ℝ, x = T.re → t = T.im → ¬w799124 u.1 x t := by
    rintro T hT x t rfl rfl hr
    exact hT (by simpa [w799124] using hr)
  have w602613 : ∀ b : ℝ, {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.Finite := fun b =>
    (hfin.image Complex.re).subset (by rintro x ⟨-, T, hT, rfl⟩; exact ⟨T, hT, rfl⟩)
  suffices H : ∀ n : ℕ, ∀ b, w668408 u.1 a b h →
      {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.ncard = n →
      ∀ v, S.M u.1 a b h v = v380217 ε v (v394181 (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) from
    H _ b hadm rfl v
  intro n
  induction n with
  | zero =>
    intro b hadm hn v
    have hempty := (Set.ncard_eq_zero (w602613 b)).1 hn
    have hnone : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∉ Ioo a b := fun T hT hx =>
      (Set.eq_empty_iff_forall_notMem.1 hempty) T.re ⟨hx, T, hT, rfl⟩
    have hM : S.M u.1 a b h = 1 := by
      apply w257634 hC hk S u.1 hadm
      intro T hT hx
      exfalso
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · exact w217862 T hT a T.im h1 rfl (hadm.2.1 T.im).1
      rcases eq_or_lt_of_le hx.2 with h2 | h2
      · exact w217862 T hT b T.im h2.symm rfl (hadm.2.1 T.im).2
      exact hnone T hT ⟨h1, h2⟩
    have hP : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = ∅ := by
      ext i
      simp only [v352400.at, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        mem_ofPred_eq]
      exact fun hi => hnone _ (w432456 i) hi.1
    rw [hM, hP, w302452, (hW d (Fin k) ε v).2.1]
    rfl
  | succ n ih =>
    intro b hadm hn v
    have w713276 : {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨x, w912682, w122750⟩ := Set.exists_max_image _ id (w602613 b) w713276
    have hxab : x ∈ Ioo a b := w912682.1
    obtain ⟨δ, hδ, w328243⟩ := w819454 (Complex.re '' {T | ¬(u.1.F T).Separable}) (hfin.image _) x
    set c := x - min δ (x - a) / 2 with hc
    have hm1 := min_le_left δ (x - a)
    have w304552 := min_le_right δ (x - a)
    have w078760 : 0 < min δ (x - a) := lt_min hδ (by linarith [hxab.1])
    have hac : a < c := by linarith
    have hcx : c < x := by linarith
    have w180670 : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ≠ c := by
      intro T hT he
      have := w328243 T.re ⟨T, hT, rfl⟩ (by rw [he, abs_lt]; constructor <;> linarith)
      linarith
    have w437631 : ∀ t, w799124 u.1 c t := fun t => by
      by_contra hr
      exact w180670 ⟨c, t⟩ hr rfl
    have hadm₁ : w668408 u.1 a c h := ⟨hac.le, fun t => ⟨(hadm.2.1 t).1, w437631 t⟩,
      fun x' hx' => hadm.2.2 x' ⟨hx'.1, hx'.2.trans (hcx.le.trans hxab.2.le)⟩⟩
    have hadm₂ : w668408 u.1 c b h := ⟨(hcx.trans hxab.2).le, fun t => ⟨w437631 t, (hadm.2.1 t).2⟩,
      fun x' hx' => hadm.2.2 x' ⟨hac.le.trans hx'.1, hx'.2⟩⟩
    have hcomp : S.M u.1 a b h = S.M u.1 c b h * S.M u.1 a c h :=
      (hC k (d + 2) S u.1 a c h hk hadm₁).1 b hadm₂
    have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc c b → T.re = x := by
      intro T hT w795422
      have w999074 : T.re ≠ b := fun he => w217862 T hT b T.im he.symm rfl (hadm.2.1 T.im).2
      have hle : T.re ≤ x := w122750 _ ⟨⟨hac.trans_le w795422.1, lt_of_le_of_ne w795422.2 w999074⟩, T, hT, rfl⟩
      exact w328243 T.re ⟨T, hT, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [w795422.1])
    have w181343 : {x' | x' ∈ Ioo a c ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'} =
        {x' | x' ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'} \ {x} := by
      ext y
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, mem_Ioo]
      constructor
      · rintro ⟨hy, hT⟩
        exact ⟨⟨⟨hy.1, by linarith [hxab.2]⟩, hT⟩, by linarith⟩
      · rintro ⟨⟨hy, T, hT, rfl⟩, w713276⟩
        refine ⟨⟨hy.1, ?_⟩, T, hT, rfl⟩
        by_contra w924030
        replace w924030 := not_lt.1 w924030
        have hle : T.re ≤ x := w122750 _ ⟨hy, T, hT, rfl⟩
        exact w713276 (w328243 _ ⟨T, hT, rfl⟩ (by rw [abs_lt]; constructor <;> linarith))
    have hnc : {x' | x' ∈ Ioo a c ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'}.ncard = n := by
      rw [w181343, Set.ncard_sdiff_singleton_of_mem w912682, hn]
      rfl
    have hsplit : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} =
        R.at u {T | T.re ∈ Ioo a c ∧ T.im < h} ∪ R.at u {T | T.re ∈ Ioo c b ∧ T.im < h} := by
      ext i
      simp only [v352400.at, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
        mem_Ioo]
      have w713276 := w180670 _ (w432456 i)
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases lt_or_gt_of_ne w713276 with h4 | h4
        · exact Or.inl ⟨⟨h1, h4⟩, h3⟩
        · exact Or.inr ⟨⟨h4, h2⟩, h3⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨h1, h2.trans (hcx.trans hxab.2)⟩, h3⟩
        · exact ⟨⟨hac.trans h1, h2⟩, h3⟩
    have hlt : ∀ p ∈ R.at u {T | T.re ∈ Ioo a c ∧ T.im < h}, ∀ q ∈ R.at u {T | T.re ∈ Ioo c b ∧ T.im < h},
        p < q := by
      intro p hp q hq
      simp only [v352400.at, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_Ioo] at hp hq
      apply (R.sorted u.v717013).lt_iff_lt.1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (hp.1.2.trans hq.1.1))
    rw [hcomp, Perm.mul_apply, ih c hadm₁ hnc v,
      w513563 hW hC hk R S u ε w432456 hε w313712 hfin hadm₂ ⟨hcx, hxab.2⟩ hcol, hsplit, w035396 _ _ hlt,
      (((hW d (Fin k) ε v).2.2.2.2 _).1 _).1]

theorem w315069 : w027920 := by
  intro hP hPl hC hO k d R S u hk
  have hW : w014962 := hP.w649264
  have hU := (hPl k (d + 2) hk).2.2 u.1
  have hfin : {T | ¬(u.1.F T).Separable}.Finite := hU.2.1
  have hsep : ∀ β, (u.1.F β).Separable → u.1.w744116 β k := hU.2.2.2.1
  have w728137 : v730958 u.1.2 = ∏ i, (Polynomial.X - Polynomial.C (R.y u.v717013 i)) := R.prod u.v717013
  have w098827 : ∀ i, (v730958 u.1.2).rootMultiplicity (R.y u.v717013 i) = 1 := by
    intro i
    have hr : (v730958 u.1.2).IsRoot (R.y u.v717013 i) := by
      rw [w728137, Polynomial.IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have h1 := (Polynomial.rootMultiplicity_pos u.2.2.ne_zero).2 hr
    have h2 := Polynomial.rootMultiplicity_le_one_of_separable u.2.2 (R.y u.v717013 i)
    omega
  have w472268 : ∀ β : ℂ, (∀ i, β ≠ R.y u.v717013 i) → (v730958 u.1.2).rootMultiplicity β = 0 := by
    intro β hβ
    apply Polynomial.rootMultiplicity_eq_zero
    rw [w728137, Polynomial.IsRoot, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa [sub_eq_zero] using hβ i
  have w432456 : ∀ i, ¬(u.1.F (R.y u.v717013 i)).Separable := by
    intro i hs
    obtain ⟨n, hn, hsum⟩ := u.2.1 (R.y u.v717013 i)
    have := w553794 hn (hsep _ hs)
    rw [w098827 i] at hsum
    omega
  have hnon : ∀ β : ℂ, (∀ i, β ≠ R.y u.v717013 i) → u.1.w744116 β k := by
    intro β hβ
    by_cases hs : (u.1.F β).Separable
    · exact hsep β hs
    · obtain ⟨n, hn, hsum⟩ := u.2.1 β
      rw [w472268 β hβ] at hsum
      simpa [← hsum] using hn
  have w751357 : ∀ β a b h h', w603054 u.1 β a b h h' →
      u.1.w744116 β (Nat.card (Quot fun v w => (S.M u.1 a b h' * (S.M u.1 a b h)⁻¹) v = w)) :=
    fun β a b h h' hi => (hO k (d + 2) S u.1 a b h h' β hk hi.1 hi.2.1 hi.2.2).1
  have w313712 : ∀ β : ℂ, (∀ i, β ≠ R.y u.v717013 i) → ∀ a b h h', w603054 u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1 := fun β hβ a b h h' hi =>
    w443845 _ (w553794 (w751357 β a b h h' hi) (hnon β hβ))
  have w036682 : ∀ i, ∃ e : Sym2 (Fin k), ¬e.IsDiag ∧ ∀ a b h h', w603054 u.1 (R.y u.v717013 i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = v388146 e := by
    intro i
    obtain ⟨a, b, h, h', hi⟩ := w788076 u.1 hfin (R.y u.v717013 i)
    obtain ⟨n, hn, hsum⟩ := u.2.1 (R.y u.v717013 i)
    rw [w098827 i] at hsum
    have hc := w553794 (w751357 _ a b h h' hi) hn
    obtain ⟨p, q, hpq, hτ⟩ :=
      w065727 (S.M u.1 a b h' * (S.M u.1 a b h)⁻¹) (by omega)
    refine ⟨s(p, q), by simpa using hpq, fun a₂ b₂ h₂ h₂' hi₂ => ?_⟩
    rw [← w808016 hC hk S u.1 hi hi₂, hτ]
    rfl
  choose ε hdiag hε using w036682
  refine ⟨ε, ⟨hdiag, ?_⟩, w432456, fun a b h v hadm => w973057 hW hC hk R S u ε w432456 hε w313712 hfin hadm v⟩
  have w660186 : ∀ᶠ a : ℝ in atTop, ∀ i, |(R.y u.v717013 i).re| < a ∧ (R.y u.v717013 i).im < a :=
    eventually_all.2 fun i => (eventually_gt_atTop _).and (eventually_gt_atTop _)
  obtain ⟨a, ⟨hadm, hcyc⟩, w264725⟩ := ((S.top u.1).and w660186).exists
  have hM : ∀ v, S.M u.1 (-a) a a v = v380217 ε v (v394181 Finset.univ) := by
    intro v
    rw [w973057 hW hC hk R S u ε w432456 hε w313712 hfin hadm v]
    congr 2
    ext i
    have := w264725 i
    simp only [v352400.at, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_Ioo, iff_true]
    exact ⟨abs_lt.1 this.1, this.2⟩
  have w462571 : ∀ (n : ℕ) v, v380217 ε v (v394181 Finset.univ ^ n) = (S.M u.1 (-a) a a ^ n) v := by
    intro n
    induction n with
    | zero => intro v; simpa using (hW d (Fin k) ε v).2.1
    | succ n ih =>
      intro v
      rw [pow_succ, (((hW d (Fin k) ε v).2.2.2.2 _).1 _).1, ih, ← hM, pow_succ', Perm.mul_apply]
  intro v w
  obtain ⟨n, -, hn⟩ := (hcyc v w).exists_pow_eq'
  exact ⟨n, by rw [w462571, hn]⟩

end w439130.w705092.w823593
