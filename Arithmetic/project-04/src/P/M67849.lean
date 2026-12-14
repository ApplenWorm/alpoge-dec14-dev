import P.M05259
import P.M28784

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w705092.Cone
open v746865
open w772194 (w685947)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private def w362052 (A : Subalgebra k K) (q : PrimeSpectrum A) : Subalgebra k K where
  carrier := w730142 A q
  mul_mem' := by
    rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
    have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
    rw [e]
    exact A.mul_mem h h'
  add_mem' := by
    rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
    have e : ((s * s' : A) : K) * (x + x') = (s' : K) * ((s : K) * x) + (s : K) * ((s' : K) * x') := by
      push_cast; ring
    rw [e]
    exact A.add_mem (A.mul_mem s'.2 h) (A.mul_mem s.2 h')
  algebraMap_mem' r :=
    ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩

private lemma w677859 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ w362052 A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma w959395 {A : Subalgebra k K} {q : PrimeSpectrum A}
    (hq : q.asIdeal.IsMaximal) :
    ∃ O : ValuationSubring K, (∀ x ∈ A, x ∈ O) ∧ (∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1) ∧
      ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1 := by
  obtain ⟨O, hle, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring)
    (q.asIdeal : Ideal A) hq.ne_top
  have hA : ∀ x ∈ A, x ∈ O := fun x hx => hle hx
  have hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1 := fun r hr =>
    (ValuationSubring.mem_nonunits_iff (A := O)).mp (hI ⟨r, hr, rfl⟩)
  refine ⟨O, hA, hlt, fun s hs => ?_⟩
  by_contra w713276
  have w242314 : O.valuation (s : K) < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (hA _ s.2)) w713276
  obtain ⟨y, i, hi, hyi⟩ := hq.exists_inv hs
  have h1 : O.valuation ((y * s : A) : K) < 1 := by
    push_cast
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((O.valuation_le_one_iff _).mpr (hA _ y.2))) w242314
  have h2 := Valuation.map_add_lt _ h1 (hlt i hi)
  rw [← Subalgebra.coe_add, hyi] at h2
  simp at h2

private def w895141 {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : Fin (Fintype.card ι - 1 + 1) ≃ ι :=
  let e := (finCongr (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩))).trans (Fintype.equivFin ι).symm
  e.trans (Equiv.swap (e 0) i₀)

private lemma w785690 {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : w895141 i₀ 0 = i₀ := by
  simp [w895141]

private def w272434 {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → K) (i₀ : ι) (hf : ∀ i, f i ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range fun i => f i / f i₀) = ⊤) : v827334 k K where
  M := Fintype.card ι - 1
  x j := f (w895141 i₀ j) / f i₀
  x_zero := by simp [w785690, div_self (hf i₀)]
  x_ne j := div_ne_zero (hf _) (hf i₀)
  w501751 := by
    rw [← hgen]
    congr 1
    ext y
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(w895141 i₀).symm i, by simp⟩

private lemma w948654 {m : ℕ} (α : Fin m → K) (hα : ∀ s, α s ≠ 0) (s : Fin m) (t : K) :
    (∏ s', Function.update α s t s') / ∏ s', α s' = t / α s := by
  rw [← Finset.prod_div_distrib, Finset.prod_eq_single s]
  · simp
  · intro s' _ hs'
    rw [Function.update_of_ne hs', div_self (hα s')]
  · simp

private lemma w494275 {A : Subalgebra k K} {q : PrimeSpectrum A} {O : ValuationSubring K}
    (hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1)
    (hu : ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1) {t : K}
    (ht : t ∈ w362052 A q) (ht' : t⁻¹ ∈ O) (h0 : t ≠ 0) : t⁻¹ ∈ w362052 A q := by
  obtain ⟨s, hs, hst⟩ := ht
  have w573381 : 1 ≤ O.valuation t := by
    have h1 : O.valuation t * O.valuation t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc (1 : _) = O.valuation t * O.valuation t⁻¹ := h1.symm
      _ ≤ O.valuation t := mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).mpr ht')
  refine ⟨⟨(s : K) * t, hst⟩, fun hq => ?_, ?_⟩
  · have h := hlt _ hq
    simp only [map_mul, hu s hs, one_mul] at h
    exact absurd w573381 (not_le.mpr h)
  · show (s : K) * t * t⁻¹ ∈ A
    rw [mul_inv_cancel_right₀ h0]
    exact s.2

theorem w857732 : w788069 := by
  intro hG k K _ _ _ _ n P ⟨W⟩ w592256 hP hdom
  classical
  let V : Fin 7 → Finset K := ![Finset.univ.image W.x, (Finset.univ.image (P.w 0)).erase 0,
    (Finset.univ.image (P.w 1)).erase 0, (Finset.univ.image (P.w 2) ∪ Finset.univ.image (P.w 3)).erase 0,
    (Finset.univ.image (P.w 3)).erase 0, (Finset.univ.image (P.w 4)).erase 0,
    insert 1 ((Finset.univ.image (P.w 4)).erase 0)]
  have hV0 : ∀ s, ∀ t ∈ V s, t ≠ 0 := by
    intro s t ht
    fin_cases s <;> simp [V] at ht
    · obtain ⟨a, rfl⟩ := ht; exact W.x_ne a
    all_goals first | exact ht.1 | (rcases ht with rfl | ht; exacts [one_ne_zero, ht.1])
  have mem : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ j, P.w i j ≠ 0 → P.w i j ∈ V s := by
    intro i s h j hj
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [V, hj]
  have back : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (3, 4), (4, 5)] →
      ∀ t ∈ V s, ∃ j, P.w i j = t := by
    intro i s h t ht
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [V] at ht <;> exact ht.2
  have w993583 : ∀ t ∈ V 3, (∃ j, P.w 2 j = t) ∨ ∃ j, P.w 3 j = t := fun t ht => by
    simp [V] at ht
    exact ht.2
  have w919241 : ∀ t ∈ V 6, t = 1 ∨ ∃ j, P.w 4 j = t := fun t ht => by
    simp [V] at ht
    rcases ht with h | h
    exacts [.inl h, .inr h.2]
  have w335640 : (1 : K) ∈ V 6 := by simp [V]
  have w713276 : ∀ s, (V s).Nonempty := by
    intro s
    fin_cases s
    · exact ⟨W.x 0, by simp [V]⟩
    · obtain ⟨j, hj⟩ := hP 0; exact ⟨_, mem 0 1 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 1; exact ⟨_, mem 1 2 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 2; exact ⟨_, mem 2 3 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 3; exact ⟨_, mem 3 4 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 4; exact ⟨_, mem 4 5 (by simp) j hj⟩
    · exact ⟨1, w335640⟩
  have w500772 : ∀ α ∈ Fintype.piFinset V, ∀ s t, t ∈ V s → Function.update α s t ∈ Fintype.piFinset V := by
    intro α hα s t ht
    rw [Fintype.mem_piFinset] at hα ⊢
    intro s'
    rcases eq_or_ne s' s with rfl | h
    · simpa using ht
    · rw [Function.update_of_ne h]; exact hα s'
  have w264864 : ∀ α ∈ Fintype.piFinset V, ∀ s, α s ≠ 0 := fun α hα s =>
    hV0 s _ (Fintype.mem_piFinset.mp hα s)
  let α₀ : Fin 7 → K := Function.update (fun s => (w713276 s).choose) 0 1
  have hα₀ : α₀ ∈ Fintype.piFinset V :=
    w500772 _ (Fintype.mem_piFinset.mpr fun s => (w713276 s).choose_spec) 0 1 (by simpa [V] using ⟨0, W.x_zero⟩)
  let F : Fintype.piFinset V → K := fun α => ∏ s, α.1 s
  have hF : ∀ α, F α ≠ 0 := fun α => Finset.prod_ne_zero_iff.mpr fun s _ => w264864 α.1 α.2 s
  have hgen : IntermediateField.adjoin k (Set.range fun α => F α / F ⟨α₀, hα₀⟩) = ⊤ := by
    rw [eq_top_iff, ← W.w501751, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    refine ⟨⟨Function.update α₀ 0 (W.x a), w500772 _ hα₀ 0 _ (by simp [V])⟩, ?_⟩
    simp only [F]
    rw [w948654 α₀ (w264864 _ hα₀) 0 (W.x a)]
    simp [α₀]
  let Y₀ := w272434 (k := k) F ⟨α₀, hα₀⟩ hF hgen
  let e := w895141 (⟨α₀, hα₀⟩ : Fintype.piFinset V)
  have hx : ∀ j j', Y₀.x j / Y₀.x j' = F (e j) / F (e j') := fun j j' =>
    div_div_div_cancel_right₀ (hF _) _ _
  let w236842 : Fintype.piFinset V → Prop := fun α => α.1 3 ∈ Finset.univ.image (P.w 3)
  let g : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun j => if w236842 (e j) then X j else 0
  have hg : ∀ j, aeval Y₀.x (g j) = if w236842 (e j) then Y₀.x j else 0 := by
    intro j; simp only [g]; split_ifs <;> simp
  have hhom : ∀ j, (g j).IsHomogeneous 1 := by
    intro j; simp only [g]; split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  have w700477 : ∀ α (hα : α ∈ Fintype.piFinset V) j (hj : P.w 3 j ≠ 0),
      w236842 (e (e.symm ⟨Function.update α 3 (P.w 3 j), w500772 α hα 3 _ (mem 3 3 (by simp) j hj)⟩)) := by
    intro α hα j hj
    simp [w236842]
  obtain ⟨w156463, w220168⟩ := hP 3
  obtain ⟨Y, hY⟩ := hG.w514618 k K Y₀ n (Y₀.M + 1) 1 g w592256 hhom
    ⟨e.symm ⟨_, w500772 _ hα₀ 3 _ (mem 3 3 (by simp) w156463 w220168)⟩, by
      convert Y₀.x_ne (e.symm ⟨_, w500772 _ hα₀ 3 _ (mem 3 3 (by simp) w156463 w220168)⟩) using 1
      exact (hg _).trans (ite_eq_left (w700477 _ hα₀ w156463 w220168))⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, a, l, hz, w477261, hgl, w974735, w127870⟩ := hb q hq
  let S := w362052 (Y.w667821 b) q
  let β : Fin 7 → K := (e b₀).1
  have hβ : ∀ s, β s ∈ V s := Fintype.mem_piFinset.mp (e b₀).2
  have w404728 : ∀ s, β s ≠ 0 := w264864 _ (e b₀).2
  have hsub : ∀ j, F (e j) / F (e b₀) ∈ S := fun j => by
    have h : Y₀.x j / Y₀.x b₀ ∈ S := w677859 (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
    convert h using 1
    exact (hx j b₀).symm
  have w568858 : ∀ s t, t ∈ V s → t / β s ∈ S := by
    intro s t ht
    have h := hsub (e.symm ⟨Function.update β s t, w500772 β (e b₀).2 s t ht⟩)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β s t, _⟩ / F (e b₀) = t / β s from
      w948654 β w404728 s t] at h
  have w887369 : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ c, c = β s → ∀ j, P.w i j / c ∈ S := by
    intro i s hi c hc j
    by_cases h : P.w i j = 0
    · rw [h, zero_div]; exact S.zero_mem
    · rw [hc]; exact w568858 s _ (mem i s hi j h)
  obtain ⟨w630743, hj1⟩ := back 0 1 (by simp) _ (hβ 1)
  obtain ⟨w367541, hj2⟩ := back 1 2 (by simp) _ (hβ 2)
  obtain ⟨w166225, w491648⟩ := back 3 4 (by simp) _ (hβ 4)
  obtain ⟨w285968, w040100⟩ := back 4 5 (by simp) _ (hβ 5)
  have w466624 : P.w 3 w166225 ≠ 0 := w491648 ▸ w404728 4
  have w336380 : P.w 4 (w285968) ≠ 0 := w040100 ▸ w404728 5
  let m : K := ∏ i, z i ^ a i
  have hm : m ∈ S := Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i).1 _
  have w885658 : ∀ j, w236842 (e j) → F (e j) / F (e b₀) / m ∈ S := by
    intro j hj
    have e1 : aeval Y₀.x (g j) / Y₀.x b₀ ^ 1 / m = F (e j) / F (e b₀) / m :=
      congrArg (· / m) ((congrArg₂ (· / ·) ((hg j).trans (ite_eq_left hj)) (pow_one _)).trans (hx j b₀))
    exact (congrArg (fun x => x ∈ S) e1).mp (w127870 j)
  have hD : P.w 3 w166225 / β 3 / m ∈ S := by
    have h := w885658 _ (w700477 β (e b₀).2 w166225 w466624)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β 3 (P.w 3 w166225), _⟩ / F (e b₀) = P.w 3 w166225 / β 3 from
      w948654 β w404728 3 _] at h
  have hbl : w236842 (e l) := by
    by_contra hn
    exact hgl ((hg l).trans (ite_eq_right hn))
  have hU : m / (P.w 3 w166225 / β 3) ∈ S := by
    have w821551 : m / (F (e l) / F (e b₀)) ∈ S := by
      have e1 : m / (aeval Y₀.x (g l) / Y₀.x b₀ ^ 1) = m / (F (e l) / F (e b₀)) :=
        congrArg (m / ·) ((congrArg₂ (· / ·) ((hg l).trans (ite_eq_left hbl)) (pow_one _)).trans (hx l b₀))
      exact (congrArg (fun x => x ∈ S) e1).mp w974735
    let γ : Fin 7 → K := (e l).1
    have hγ : ∀ s, γ s ∈ V s := Fintype.mem_piFinset.mp (e l).2
    obtain ⟨j, hj⟩ : ∃ j, P.w 3 j = γ 3 := by simpa [w236842] using hbl
    have hsplit : F (e l) / F (e b₀) = γ 3 / β 3 * ∏ s ∈ Finset.univ.erase 3, γ s / β s := by
      simp only [F]
      rw [← Finset.prod_div_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 3)]
    have hr : ∏ s ∈ Finset.univ.erase 3, γ s / β s ∈ S := Subalgebra.prod_mem _ fun s _ => w568858 s _ (hγ s)
    have hr0 : ∏ s ∈ Finset.univ.erase 3, γ s / β s ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => div_ne_zero (w264864 _ (e l).2 s) (w404728 s)
    have hj0 : P.w 3 j ≠ 0 := hj ▸ w264864 _ (e l).2 3
    have hu := S.mul_mem (w887369 3 4 (by simp) _ w491648 j) hr
    have key : m / (P.w 3 w166225 / β 3) =
        m / (F (e l) / F (e b₀)) * (P.w 3 j / P.w 3 w166225 * ∏ s ∈ Finset.univ.erase 3, γ s / β s) := by
      rw [hsplit, ← hj]
      field_simp [w404728 3]
    rw [key]
    exact S.mul_mem w821551 hu
  obtain ⟨w079641, w503105, w750884, w750152, w315701⟩ : ∃ w079641, P.w 2 w079641 ≠ 0 ∧ (∀ j, P.w 2 j / P.w 2 w079641 ∈ S) ∧
      P.w 3 w166225 / P.w 2 w079641 / m ∈ S ∧ m / (P.w 3 w166225 / P.w 2 w079641) ∈ S := by
    by_cases hB : ∃ w271445, P.w 3 w271445 = β 3
    · obtain ⟨w271445, hj0⟩ := hB
      obtain ⟨O, w896754, w509703, hOu⟩ := w959395 (A := Y.w667821 b) hq
      have hk : ∀ c : k, algebraMap k K c ∈ O := fun c => w896754 _ ((Y.w667821 b).algebraMap_mem c)
      obtain ⟨w079641, w667311⟩ := hdom w166225 O hk
      have w503105 : P.w 2 w079641 ≠ 0 := by
        intro h
        rw [h, map_zero] at w667311
        exact w466624 ((Valuation.zero_iff _).mp (le_antisymm w667311 zero_le))
      have w877520 : β 3 / P.w 3 w166225 ∈ S := by
        rw [← hj0]; exact w887369 3 4 (by simp) _ w491648 w271445
      have ht : P.w 2 w079641 / P.w 3 w166225 ∈ S := by
        have h := S.mul_mem (w568858 3 _ (mem 2 3 (by simp) w079641 w503105)) w877520
        rwa [show P.w 2 w079641 / β 3 * (β 3 / P.w 3 w166225) = P.w 2 w079641 / P.w 3 w166225 by field_simp [w404728 3]] at h
      have ht' : (P.w 2 w079641 / P.w 3 w166225)⁻¹ ∈ O := by
        rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ w667311 zero_le
      have hc : P.w 3 w166225 / P.w 2 w079641 ∈ S := by
        have h := w494275 w509703 hOu ht ht' (div_ne_zero w503105 w466624)
        rwa [inv_div] at h
      have w400513 : 1 / m ∈ S := by
        have h := w885658 b₀ (Finset.mem_image.mpr ⟨w271445, Finset.mem_univ _, hj0⟩)
        rwa [div_self (hF _)] at h
      refine ⟨w079641, w503105, fun j => ?_, ?_, ?_⟩
      · by_cases h : P.w 2 j = 0
        · rw [h, zero_div]; exact S.zero_mem
        · have h' := S.mul_mem (S.mul_mem (w568858 3 _ (mem 2 3 (by simp) j h)) w877520) hc
          rwa [show P.w 2 j / β 3 * (β 3 / P.w 3 w166225) * (P.w 3 w166225 / P.w 2 w079641) = P.w 2 j / P.w 2 w079641 by
            field_simp [w404728 3]] at h'
      · rw [div_eq_mul_one_div (P.w 3 w166225 / P.w 2 w079641) m]
        exact S.mul_mem hc w400513
      · rw [div_div_eq_mul_div, mul_div_assoc]
        exact S.mul_mem hm ht
    · obtain ⟨w079641, w667311⟩ := (w993583 _ (hβ 3)).resolve_right hB
      refine ⟨w079641, w667311 ▸ w404728 3, w887369 2 3 (by simp) _ w667311, ?_, ?_⟩
      · rw [w667311]; exact hD
      · rw [w667311]; exact hU
  refine ⟨z, a, ![w630743, w367541, w079641, w166225, w285968], ⟨fun i => ⟨(hz i).1, (hz i).2.1⟩, w477261, fun i => (hz i).2.2, ?_⟩, ?_⟩
  · have w328243 : w938749 (fun j : Fin (0 + 2) => (![0, 1] : Fin (0 + 2) → K) j / ![0, 1] 1) = -1 := by
      have h0 : (Finset.univ : Finset (Fin (0 + 2))).erase 0 = {1} := by ext j; fin_cases j <;> simp
      have h1 : (Finset.univ : Finset (Fin (0 + 2))).erase 1 = {0} := by ext j; fin_cases j <;> simp
      rw [w938749, Fin.prod_univ_two, h0, h1]
      simp
    refine ⟨1, by simp, fun j => ?_, ?_, ?_⟩
    · show _ ∈ S
      fin_cases j
      · simp
      · simp
    · show _ ∈ S
      rw [w328243]
      simp
    · show _ ∈ S
      rw [w328243]
      simp
  · refine ⟨fun i => ?_, ?_, w750152, w315701⟩
    · fin_cases i
      · exact ⟨hj1 ▸ w404728 1, w887369 0 1 (by simp) _ hj1⟩
      · exact ⟨hj2 ▸ w404728 2, w887369 1 2 (by simp) _ hj2⟩
      · exact ⟨w503105, w750884⟩
      · exact ⟨w466624, w887369 3 4 (by simp) _ w491648⟩
      · exact ⟨w336380, w887369 4 5 (by simp) _ w040100⟩
    · show P.w 4 w285968 ∈ S ∨ (P.w 4 w285968)⁻¹ ∈ S
      rcases w919241 _ (hβ 6) with w911673 | ⟨p, hp⟩
      · left
        have h := w568858 6 _ (mem 4 6 (by simp) w285968 w336380)
        rwa [w911673, div_one] at h
      · right
        have h := S.mul_mem (w568858 6 1 w335640) (w887369 4 5 (by simp) _ w040100 p)
        rwa [hp, show 1 / β 6 * (β 6 / P.w 4 w285968) = (P.w 4 w285968)⁻¹ by field_simp [w404728 6]] at h

end w439130.w705092.Cone
