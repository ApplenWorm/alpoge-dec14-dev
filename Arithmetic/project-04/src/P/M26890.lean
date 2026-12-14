import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w783769

open Module Submodule

variable {M : Type} [AddCommGroup M] [Module ℂ M] {t : Module.End ℂ M} {F : ℤ → Submodule ℂ M}

theorem v027533 (hF : ∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) (j : ℕ) :
    ∀ n f, f ∈ F n → (t ^ j) f ∈ F (n + j) := by
  induction j with
  | zero => intro n f hf; simpa using hf
  | succ j ih =>
    intro n f hf
    rw [pow_succ', Module.End.mul_apply]
    have e : n + ((j + 1 : ℕ) : ℤ) = n + j + 1 := by push_cast; ring
    rw [e]
    exact (hF (n + j) _).2 (ih n f hf)

theorem v270374 (hmono : Monotone F) (hF : ∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) (m : ℤ) :
    F m ⊓ (F m).map t = (F (m - 1)).map t := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_map]
  constructor
  · rintro ⟨hx, f, _, rfl⟩
    exact ⟨f, (hF (m - 1) f).1 (by rwa [sub_add_cancel]), rfl⟩
  · rintro ⟨f, hf, rfl⟩
    have h := (hF (m - 1) f).2 hf
    rw [sub_add_cancel] at h
    exact ⟨h, f, hmono (by linarith : m - 1 ≤ m) hf, rfl⟩

theorem inj (hmono : Monotone F) (hF : ∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) {m0 : ℤ}
    (h0 : F m0 = ⊥) : Function.Injective t := by
  intro x y h
  have h1 : t (x - y) ∈ F (m0 - 1 + 1) := by rw [map_sub, h, sub_self]; exact zero_mem _
  have h2 := hmono (by linarith : m0 - 1 ≤ m0) ((hF _ _).1 h1)
  rw [h0, Submodule.mem_bot, sub_eq_zero] at h2
  exact h2

theorem v896824 (hmono : Monotone F) (hF : ∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m)
    (hinj : Function.Injective t) [hfd : ∀ m, FiniteDimensional ℂ (F m)] (m : ℤ) :
    finrank ℂ ↥(F m ⊔ (F m).map t) + finrank ℂ (F (m - 1)) = 2 * finrank ℂ (F m) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (F m) ((F m).map t)
  rw [v270374 hmono hF] at h
  have e1 := (Submodule.equivMapOfInjective t hinj (F m)).finrank_eq
  have e2 := (Submodule.equivMapOfInjective t hinj (F (m - 1))).finrank_eq
  omega

theorem w647796 (hmono : Monotone F) (hF : ∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) (m : ℤ) :
    F m ⊔ (F m).map t ≤ F (m + 1) :=
  sup_le (hmono (by linarith)) (Submodule.map_le_iff_le_comap.2 fun f hf => (hF m f).2 hf)

theorem w006465 (hmono : Monotone F) (hF : ∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) {m0 : ℤ}
    (h0 : F m0 = ⊥) (ρ : ℕ) [hfd : ∀ m, FiniteDimensional ℂ (F m)]
    (hρ : ∀ m, finrank ℂ (F (m + 1)) ≤ finrank ℂ (F m) + ρ) :
    ∃ N, m0 ≤ N ∧ ∀ m, N ≤ m → F (m + 1) = F m ⊔ (F m).map t := by
  have hinj := inj hmono hF h0
  let d : ℤ → ℤ := fun m => (finrank ℂ (F m) : ℤ)
  have hA : ∀ m, 2 * d m ≤ d (m + 1) + d (m - 1) := by
    intro m
    have h1 := v896824 hmono hF hinj m
    have h2 := Submodule.finrank_mono (w647796 hmono hF m)
    simp only [d]; omega
  have hB : ∀ m, d m ≤ d (m - 1) + ρ := by
    intro m
    have h := hρ (m - 1)
    rw [sub_add_cancel] at h
    simp only [d]; omega
  have hC : ∀ m, d (m - 1) ≤ d m := by
    intro m
    have h := Submodule.finrank_mono (hmono (by linarith : m - 1 ≤ m))
    simp only [d]; omega
  let q : ℤ → ℤ := fun m => d m - d (m - 1)
  have hqm : ∀ m, q m ≤ q (m + 1) := by
    intro m; have := hA m; simp only [q, add_sub_cancel_right]; omega
  let A : Set ℕ := {k | ∃ m, m0 ≤ m ∧ (k : ℤ) = q m}
  have w346887 : A.Nonempty := ⟨(q m0).toNat, m0, le_rfl, by have := hC m0; simp only [q]; omega⟩
  have w931681 : BddAbove A := ⟨ρ, by rintro k ⟨m, _, hk⟩; have := hB m; simp only [q] at hk; omega⟩
  obtain ⟨m1, hm1, hK⟩ := Nat.sSup_mem w346887 w931681
  have w112245 : ∀ m, m1 ≤ m → q m1 ≤ q m := by
    intro m hm
    induction m, hm using Int.leInduction with
    | base => exact le_rfl
    | succ m _ ih => exact ih.trans (hqm m)
  have hle : ∀ m, m0 ≤ m → q m ≤ sSup A := by
    intro m hm
    have hmem : (q m).toNat ∈ A := ⟨m, hm, by have := hC m; simp only [q]; omega⟩
    have := le_csSup w931681 hmem
    omega
  refine ⟨m1, hm1, fun m hm => ?_⟩
  have e1 := w112245 m hm
  have e2 := w112245 (m + 1) (by linarith)
  have w694113 := hle m (by linarith)
  have w033666 := hle (m + 1) (by linarith)
  have key : d (m + 1) + d (m - 1) = 2 * d m := by
    simp only [q, add_sub_cancel_right] at e1 e2 w694113 w033666 hK; omega
  have h1 := v896824 hmono hF hinj m
  symm
  apply Submodule.eq_of_le_of_finrank_eq (w647796 hmono hF m)
  simp only [d] at key
  omega

theorem w777993 {p q : Submodule ℂ M} (h : p ≤ q) :
    ∃ C, C ≤ q ∧ Disjoint C p ∧ C ⊔ p = q := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl p
  refine ⟨q ⊓ C', inf_le_left, hC'.symm.disjoint.mono_left inf_le_right, ?_⟩
  rw [inf_sup_assoc_of_le C' h, sup_comm C' p, hC'.sup_eq_top, inf_top_eq]

end w783769

namespace w783769

open Module Submodule

variable {M : Type} [AddCommGroup M] [Module ℂ M] {t : Module.End ℂ M} {F : ℤ → Submodule ℂ M}
  {κ : Type} [Fintype κ] {b : κ → M} {w : κ → ℤ}

omit [Fintype κ] in
theorem v735193 (hmono : Monotone F) (hF : ∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) {m0 : ℤ}
    (h0 : F m0 = ⊥) (hb : ∀ i, b i ∈ F (w i))
    (w477261 : ∀ m, F m ≤ span ℂ (b '' {i | w i = m}) ⊔ (F (m - 1) ⊔ (F (m - 1)).map t)) (m : ℤ) :
    F m = span ℂ {f | ∃ (i : κ) (j : ℕ), w i + j ≤ m ∧ f = (t ^ j) (b i)} := by
  apply le_antisymm
  · suffices H : ∀ m, m0 ≤ m →
        F m ≤ span ℂ {f | ∃ (i : κ) (j : ℕ), w i + j ≤ m ∧ f = (t ^ j) (b i)} by
      rcases le_total m0 m with h | h
      · exact H m h
      · exact (hmono h).trans (by rw [h0]; exact bot_le)
    intro m hm
    induction m, hm using Int.leInduction with
    | base => rw [h0]; exact bot_le
    | succ m _ ih =>
      refine (w477261 (m + 1)).trans ?_
      rw [add_sub_cancel_right]
      refine sup_le ?_ (sup_le ?_ ?_)
      · rw [span_le]
        rintro _ ⟨i, hi, rfl⟩
        rw [Set.mem_ofPred_eq] at hi
        exact subset_span ⟨i, 0, by push_cast; omega, by simp⟩
      · exact ih.trans (span_mono fun f ⟨i, j, h, e⟩ => ⟨i, j, by omega, e⟩)
      · calc (F m).map t ≤
              (span ℂ {f | ∃ (i : κ) (j : ℕ), w i + j ≤ m ∧ f = (t ^ j) (b i)}).map t :=
              Submodule.map_mono ih
          _ = span ℂ (t '' {f | ∃ (i : κ) (j : ℕ), w i + j ≤ m ∧ f = (t ^ j) (b i)}) :=
              Submodule.map_span _ _
          _ ≤ _ := by
              apply span_mono
              rintro _ ⟨f, ⟨i, j, h, rfl⟩, rfl⟩
              exact ⟨i, j + 1, by push_cast; omega, by rw [pow_succ', Module.End.mul_apply]⟩
  · rw [span_le]
    rintro f ⟨i, j, h, rfl⟩
    exact hmono h (v027533 hF j _ _ (hb i))

theorem w721853 (hF : ∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) {m0 : ℤ} (hb : ∀ i, b i ∈ F (w i))
    (hw0 : ∀ i, m0 < w i)
    (hnew : ∀ m (g : κ → ℂ), (∑ i, if w i = m then g i • b i else 0) ∈
      F (m - 1) ⊔ (F (m - 1)).map t → ∀ i, w i = m → g i = 0) :
    ∀ m (g : κ → ℂ), (∑ i, if w i ≤ m then g i • (t ^ (m - w i).toNat) (b i) else 0) ∈ F (m - 1) →
      ∀ i, w i ≤ m → g i = 0 := by
  suffices H : ∀ m, m0 ≤ m → ∀ (g : κ → ℂ),
      (∑ i, if w i ≤ m then g i • (t ^ (m - w i).toNat) (b i) else 0) ∈ F (m - 1) →
        ∀ i, w i ≤ m → g i = 0 by
    intro m
    rcases le_total m0 m with h | h
    · exact H m h
    · intro g _ i hi; exact absurd (hw0 i) (by omega)
  intro m hm
  induction m, hm using Int.leInduction with
  | base => intro g _ i hi; exact absurd (hw0 i) (by omega)
  | succ m _ ih =>
    intro g hg
    have w220495 : ∀ i, (if w i ≤ m + 1 then g i • (t ^ (m + 1 - w i).toNat) (b i) else 0) =
        (if w i = m + 1 then g i • b i else 0) +
          t (if w i ≤ m then g i • (t ^ (m - w i).toNat) (b i) else 0) := by
      intro i
      by_cases h1 : w i = m + 1
      · have h2 : ¬ w i ≤ m := by omega
        have h4 : (m + 1 - w i).toNat = 0 := by omega
        rw [if_pos (by omega : w i ≤ m + 1), if_pos h1, if_neg h2, map_zero, add_zero, h4,
          pow_zero, Module.End.one_apply]
      · by_cases h2 : w i ≤ m
        · have h3 : w i ≤ m + 1 := by omega
          have h4 : (m + 1 - w i).toNat = (m - w i).toNat + 1 := by omega
          rw [if_pos h3, if_neg h1, if_pos h2, h4, pow_succ', Module.End.mul_apply, map_smul,
            zero_add]
        · have h3 : ¬ w i ≤ m + 1 := by omega
          rw [if_neg h3, if_neg h1, if_neg h2, map_zero, add_zero]
    obtain ⟨L, hL⟩ : ∃ L, L = ∑ i, if w i ≤ m then g i • (t ^ (m - w i).toNat) (b i) else 0 :=
      ⟨_, rfl⟩
    have w332425 : L ∈ F m := by
      rw [hL]
      refine sum_mem fun i _ => ?_
      split_ifs with h
      · refine smul_mem _ _ ?_
        have := v027533 hF (m - w i).toNat _ _ (hb i)
        rwa [show w i + ((m - w i).toNat : ℤ) = m by omega] at this
      · exact zero_mem _
    rw [Finset.sum_congr rfl (fun i _ => w220495 i), Finset.sum_add_distrib, ← map_sum, ← hL,
      add_sub_cancel_right] at hg
    have hN : (∑ i, if w i = m + 1 then g i • b i else 0) ∈
        F (m + 1 - 1) ⊔ (F (m + 1 - 1)).map t := by
      rw [add_sub_cancel_right]
      have := Submodule.sub_mem _ (Submodule.mem_sup_left hg)
        (Submodule.mem_sup_right (Submodule.mem_map_of_mem w332425) :
          t L ∈ F m ⊔ (F m).map t)
      simpa using this
    have hz := hnew (m + 1) g hN
    have w595136 : (∑ i, if w i = m + 1 then g i • b i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        split_ifs with h
        · rw [hz i h, zero_smul]
        · rfl
    rw [w595136, zero_add] at hg
    have hL' : L ∈ F (m - 1) := (hF (m - 1) L).1 (by rwa [sub_add_cancel])
    intro i hi
    rcases eq_or_lt_of_le hi with h | h
    · exact hz i h
    · exact ih g (hL ▸ hL') i (by omega)

end w783769

namespace w783769

open Module Submodule

variable {M : Type} [AddCommGroup M] [Module ℂ M] {t : Module.End ℂ M} {F : ℤ → Submodule ℂ M}
  {κ : Type} [Fintype κ] {b : κ → M} {w : κ → ℤ}

theorem v255836 (hmono : Monotone F) (hF : ∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) {m0 : ℤ}
    (hb : ∀ i, b i ∈ F (w i)) (hw0 : ∀ i, m0 < w i)
    (w633877 : ∀ m (g : κ → ℂ), (∑ i, if w i ≤ m then g i • (t ^ (m - w i).toNat) (b i) else 0) ∈
      F (m - 1) → ∀ i, w i ≤ m → g i = 0) :
    LinearIndependent ℂ (fun z : κ × ℕ => (t ^ z.2) (b z.1)) := by
  classical
  rw [linearIndependent_iff']
  suffices H : ∀ m, m0 ≤ m → ∀ (s : Finset (κ × ℕ)) (g : κ × ℕ → ℂ),
      (∀ z ∈ s, w z.1 + z.2 ≤ m) → ∑ z ∈ s, g z • (t ^ z.2) (b z.1) = 0 → ∀ z ∈ s, g z = 0 by
    intro s g hs z hz
    refine H (m0 + ((∑ y ∈ s, (w y.1 + y.2 - m0).toNat : ℕ) : ℤ))
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) s g (fun y hy => ?_) hs z hz
    have := Finset.single_le_sum (f := fun y : κ × ℕ => (w y.1 + y.2 - m0).toNat)
      (fun _ _ => Nat.zero_le _) hy
    omega
  intro m hm
  induction m, hm using Int.leInduction with
  | base =>
    intro s g hs _ z hz
    have := hs z hz
    have := hw0 z.1
    omega
  | succ m _ ih =>
    intro s g hs hsum
    have hsplit := Finset.sum_filter_add_sum_filter_not s (fun z => w z.1 + z.2 = m + 1)
      (fun z => g z • (t ^ z.2) (b z.1))
    rw [hsum] at hsplit
    have w800715 : ∑ z ∈ s.filter (fun z => ¬ (w z.1 + z.2 = m + 1)), g z • (t ^ z.2) (b z.1) ∈
        F m := by
      refine sum_mem fun z hz => ?_
      rw [Finset.mem_filter] at hz
      have h1 := hs z hz.1
      exact smul_mem _ _ (hmono (by omega : w z.1 + z.2 ≤ m) (v027533 hF z.2 _ _ (hb z.1)))
    have htop : ∑ z ∈ s.filter (fun z => w z.1 + z.2 = m + 1), g z • (t ^ z.2) (b z.1) ∈ F m := by
      rw [eq_neg_of_add_eq_zero_left hsplit]
      exact neg_mem w800715
    let k : κ → ℕ := fun i => (m + 1 - w i).toNat
    let g' : κ → ℂ := fun i => if (i, k i) ∈ s then g (i, k i) else 0
    have hconv : ∑ z ∈ s.filter (fun z => w z.1 + z.2 = m + 1), g z • (t ^ z.2) (b z.1) =
        ∑ i, if w i ≤ m + 1 then g' i • (t ^ (m + 1 - w i).toNat) (b i) else 0 := by
      rw [← Finset.sum_fiberwise (s.filter (fun z => w z.1 + z.2 = m + 1)) Prod.fst]
      refine Finset.sum_congr rfl fun i _ => ?_
      have w423081 : ∀ z ∈ (s.filter (fun z => w z.1 + z.2 = m + 1)).filter (fun z => z.1 = i),
          g z • (t ^ z.2) (b z.1) = if (i, k i) = z then g z • (t ^ z.2) (b z.1) else 0 := by
        intro z hz
        simp only [Finset.mem_filter] at hz
        have : (i, k i) = z := by
          obtain ⟨⟨_, h1⟩, h2⟩ := hz
          ext
          · exact h2.symm
          · simp only [k]; subst h2; omega
        rw [if_pos this]
      rw [Finset.sum_congr rfl w423081, Finset.sum_ite_eq]
      simp only [Finset.mem_filter, g', k]
      by_cases h1 : w i ≤ m + 1
      · by_cases h2 : (i, (m + 1 - w i).toNat) ∈ s
        · rw [if_pos ⟨⟨h2, by omega⟩, trivial⟩, if_pos h1, if_pos h2]
        · rw [if_neg (fun h => h2 h.1.1), if_pos h1, if_neg h2, zero_smul]
      · rw [if_neg (fun h => h1 (by omega)), if_neg h1]
    rw [hconv] at htop
    have hz' := w633877 (m + 1) g' (by rw [add_sub_cancel_right]; exact htop)
    have w913520 : ∀ z ∈ s, w z.1 + z.2 = m + 1 → g z = 0 := by
      intro z hz hw
      have e : (z.1, k z.1) = z := Prod.ext rfl (by simp only [k]; omega)
      have := hz' z.1 (by omega)
      simp only [g'] at this
      rw [e, if_pos hz] at this
      exact this
    have w008460 : ∑ z ∈ s.filter (fun z => w z.1 + z.2 = m + 1), g z • (t ^ z.2) (b z.1) = 0 :=
      Finset.sum_eq_zero fun z hz => by
        rw [Finset.mem_filter] at hz
        rw [w913520 z hz.1 hz.2, zero_smul]
    rw [w008460, zero_add] at hsplit
    have w667263 := ih (s.filter (fun z => ¬ (w z.1 + z.2 = m + 1))) g
      (fun z hz => by rw [Finset.mem_filter] at hz; have := hs z hz.1; omega) hsplit
    intro z hz
    by_cases hw : w z.1 + z.2 = m + 1
    · exact w913520 z hz hw
    · exact w667263 z (Finset.mem_filter.2 ⟨hz, hw⟩)

theorem v728609 (hmono : Monotone F) (hF : ∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) {N : ℤ} (ρ : ℕ)
    [hfd : ∀ m, FiniteDimensional ℂ (F m)]
    (hρ : ∀ m, finrank ℂ (F (m + 1)) ≤ finrank ℂ (F m) + ρ)
    (hb : ∀ i, b i ∈ F (w i)) (w627839 : ∀ i, w i ≤ N)
    (w633877 : ∀ m (g : κ → ℂ), (∑ i, if w i ≤ m then g i • (t ^ (m - w i).toNat) (b i) else 0) ∈
      F (m - 1) → ∀ i, w i ≤ m → g i = 0) :
    Fintype.card κ ≤ ρ := by
  have hu : ∀ i, (t ^ (N - w i).toNat) (b i) ∈ F N := by
    intro i
    have := v027533 hF (N - w i).toNat _ _ (hb i)
    rwa [show w i + ((N - w i).toNat : ℤ) = N by have := w627839 i; omega] at this
  let u : κ → F N := fun i => ⟨(t ^ (N - w i).toNat) (b i), hu i⟩
  let P : Submodule ℂ (F N) := (F (N - 1)).comap (F N).subtype
  have hli : LinearIndependent ℂ (P.mkQ ∘ u) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : P.mkQ (∑ i, g i • u i) = 0 := by simpa [map_sum, map_smul] using hg
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    have h2 : (∑ i, if w i ≤ N then g i • (t ^ (N - w i).toNat) (b i) else 0) ∈ F (N - 1) := by
      have e : (∑ i, if w i ≤ N then g i • (t ^ (N - w i).toNat) (b i) else 0) =
          ((∑ i, g i • u i : F N) : M) := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [if_pos (w627839 i)]
        rfl
      rw [e]
      exact h1
    intro i
    exact w633877 N g h2 i (w627839 i)
  have h1 := hli.fintype_card_le_finrank
  have h2 := Submodule.finrank_quotient_add_finrank P
  have h3 : finrank ℂ P = finrank ℂ (F (N - 1)) :=
    (Submodule.comapSubtypeEquivOfLe (hmono (by linarith : N - 1 ≤ N))).finrank_eq
  have h4 := hρ (N - 1)
  rw [sub_add_cancel] at h4
  omega

end w783769

theorem w783769 : w095931 := by
  intro M _ _ t F ρ hmono hF ⟨m0, h0⟩ _ hfin
  have hfd : ∀ m, FiniteDimensional ℂ (F m) := fun m => Module.Finite.of_fg (hfin m).1
  have hρ : ∀ m, Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + ρ := fun m => (hfin m).2
  obtain ⟨N, w595136, hN⟩ := w783769.w006465 hmono hF h0 ρ hρ
  have hV : ∀ m, F (m - 1) ⊔ (F (m - 1)).map t ≤ F m := fun m => by
    have := w783769.w647796 hmono hF (m - 1)
    rwa [sub_add_cancel] at this
  choose C w579527 w939335 w844318 using fun m => w783769.w777993 (hV m)
  have w500698 : ∀ m, FiniteDimensional ℂ (C m) := fun m =>
    Submodule.finiteDimensional_of_le (w579527 m)
  let κ := Σ m : (Finset.Icc (m0 + 1) N), Fin (Module.finrank ℂ (C m))
  let b : κ → M := fun i => (Module.finBasis ℂ (C i.1) i.2 : M)
  let w : κ → ℤ := fun i => i.1
  have w532205 : ∀ i, b i ∈ C (w i) := fun i => Subtype.prop _
  have hb : ∀ i, b i ∈ F (w i) := fun i => w579527 _ (w532205 i)
  have hwI : ∀ i, m0 + 1 ≤ w i ∧ w i ≤ N := fun i => Finset.mem_Icc.1 i.1.2
  have w477261 : ∀ m, F m ≤
      Submodule.span ℂ (b '' {i | w i = m}) ⊔ (F (m - 1) ⊔ (F (m - 1)).map t) := by
    intro m
    by_cases hm : m ∈ Finset.Icc (m0 + 1) N
    · rw [← w844318 m]
      refine sup_le_sup_right ?_ _
      intro x hx
      have hr := (Module.finBasis ℂ (C m)).sum_repr ⟨x, hx⟩
      have hx' : x = ∑ j, ((Module.finBasis ℂ (C m)).repr ⟨x, hx⟩ j) •
          ((Module.finBasis ℂ (C m) j : C m) : M) := by
        have := congrArg Subtype.val hr
        rw [Submodule.coe_sum] at this
        exact this.symm
      rw [hx']
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨⟨m, hm⟩, j⟩, rfl, rfl⟩)
    · refine le_sup_of_le_right ?_
      rw [Finset.mem_Icc] at hm
      by_cases h : m ≤ m0
      · exact (hmono h).trans (by rw [h0]; exact bot_le)
      · have := hN (m - 1) (by omega)
        rw [sub_add_cancel] at this
        exact this.le
  have hnew : ∀ m (g : κ → ℂ), (∑ i, if w i = m then g i • b i else 0) ∈
      F (m - 1) ⊔ (F (m - 1)).map t → ∀ i, w i = m → g i = 0 := by
    intro m g hg i hi
    obtain ⟨⟨m', hm'⟩, j⟩ := i
    change m' = m at hi
    subst hi
    have hC : (∑ i, if w i = m' then g i • b i else 0) ∈ C m' := by
      refine Submodule.sum_mem _ fun i _ => ?_
      split_ifs with h
      · exact Submodule.smul_mem _ _ (h ▸ w532205 i)
      · exact Submodule.zero_mem _
    have w579418 := Submodule.disjoint_def.1 (w939335 m') _ hC hg
    rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨m', hm'⟩] at w579418
    · have li := (Module.finBasis ℂ (C m')).linearIndependent.map' (C m').subtype
        (Submodule.ker_subtype _)
      refine Fintype.linearIndependent_iff.1 li (fun j => g ⟨⟨m', hm'⟩, j⟩) ?_ j
      simpa [b, w] using w579418
    · intro m'' _ w713276
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro h
      exact w713276 (Subtype.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw0 : ∀ i, m0 < w i := fun i => by have := hwI i; omega
  have w633877 := w783769.w721853 hF hb hw0 hnew
  have hli := w783769.v255836 hmono hF hb hw0 w633877
  have hcard := w783769.v728609 hmono hF ρ hρ hb (fun i => (hwI i).2) w633877
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, b ∘ e.symm, w ∘ e.symm, hcard, fun i => hb _, ?_, fun m => ?_⟩
  · exact hli.comp (fun z : Fin (Fintype.card κ) × ℕ => (e.symm z.1, z.2))
      (fun x y h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (e.symm.injective h.1) h.2)
  · rw [w783769.v735193 hmono hF h0 hb w477261 m]
    congr 1
    ext f
    constructor
    · rintro ⟨i, j, h, rfl⟩
      exact ⟨e i, j, by simpa using h, by simp⟩
    · rintro ⟨i, j, h, rfl⟩
      exact ⟨e.symm i, j, h, rfl⟩

end w439130.w705092.v028199
