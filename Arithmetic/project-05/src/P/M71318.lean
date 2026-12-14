module

public import P.M33330

@[expose] public section

noncomputable section

namespace w439130.V.w052580.w033809

open MvPolynomial Encodable w439130.V.w618655

section w597469

lemma w854087 {N : ℕ} (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

lemma w421472 {α β : Type} (p : β → α → Bool) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true) :
    ∃ w660904 : List β, w660904.length = l.length ∧ (w660904.zip l).all (fun q => p q.1 q.2) = true := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨w660904, hlen, w264725⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    exact ⟨y :: w660904, by simp [hlen], by simp [hy, w264725]⟩

variable (hL : w173926)
include hL

lemma w598594 (p q : List v107705) :
    w066001 (v107705.v580090 p q) = (List.zipWith (fun r s => w066001 r * w066001 s) p q).sum := by
  induction p generalizing q with
  | nil => simp [v107705.v580090, v107705.val]
  | cons r p ih =>
    cases q with
    | nil => simp [v107705.v580090, v107705.val]
    | cons s q =>
      have := ih q
      simp only [v107705.v580090] at this ⊢
      rw [List.zipWith_cons_cons, List.flatten_cons, w088399 hL, w261197 hL, this,
        List.zipWith_cons_cons, List.sum_cons]

lemma w271089 {m : ℕ} (c d : Fin m → v107705) :
    w066001 (v107705.v580090 (List.ofFn c) (List.ofFn d)) = ∑ i, w066001 (c i) * w066001 (d i) := by
  rw [w598594 hL]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
      ih]


lemma w604221 {m : ℕ} (c : Fin m → v107705) (q : List v107705) (hq : q.length = m) :
    w066001 (v107705.v580090 (List.ofFn c) q) =
      ∑ i : Fin m, w066001 (c i) * w066001 (q[(i : ℕ)]'(by omega)) := by
  rw [w598594 hL]
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    cases q with
    | nil => simp at hq
    | cons s q =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hq
      rw [List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
        ih (fun i => c i.succ) q hq]
      rfl

lemma w576342 {K : Type} [Field K] (N : ℕ) (ζ : ℕ → K) (W : v107705)
    (fr : List (v107705 × v107705))
    (hD : ∀ d : Fin fr.length, w066001 fr[d].1 ∈ supported ℤ (Set.Iio N))
    (hp : ∀ d : Fin fr.length, w066001 fr[d].2 ∈ supported ℤ (Set.Iio (N + 1)))
    (w339700 : ∀ d : Fin fr.length, aeval ζ (w066001 fr[d].1) ≠ 0) (w547309 : aeval ζ (w066001 W) = 0)
    (hζ : ∀ d : Fin fr.length,
      aeval ζ (w066001 fr[d].1) * ζ (N + 1 + d) = aeval ζ (w066001 fr[d].2))
    (w441061 : ∀ f ∈ supported ℤ (Set.Iio (N + 1)), aeval ζ f = 0 → w066001 W ∣ f)
    (q : v107705) (hq : w066001 q ∈ supported ℤ (Set.Iio (N + 1 + fr.length)))
    (w190203 : aeval ζ (w066001 q) = 0) :
    ∃ cert : v107705 × List v107705, cert.1.v551558 N = true ∧
      ((cert.1.mul q).v121055 (v107705.v580090 cert.2
        (w706430.equations (W, fr, [], [], []) N))).v450230 = true := by
  classical
  obtain ⟨E, hE, w044184, hmem⟩ := w309600 N fr.length ζ (w066001 W)
    (fun d => w066001 fr[d].1) (fun d => w066001 fr[d].2) hD hp w339700 w547309 hζ w441061 _ hq w190203
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  obtain ⟨w277091, w139988, w488631⟩ := w748166 hL E N [] (by
    intro i hi
    left
    have := (mem_supported.1 hE) hi
    simpa using this)
  choose rc hrc using fun i => v281767 hL (c i)
  refine ⟨(w277091, List.ofFn rc), ?_, ?_⟩
  · simp only [v107705.v551558, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨w488631, ?_⟩
    have : ¬ w277091.v450230 = true := by
      rw [w975827 hL, w139988]
      rintro rfl
      simp at w044184
    simpa using this
  · rw [w975827 hL, w520828 hL, w261197 hL, sub_eq_zero, w139988, ← hc]
    rw [w604221 hL rc _ (by simp [w706430.equations])]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    congr 1
    · simp [w706430.equations, (hrc 0).1]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have heq : (w706430.equations (W, fr, [], [], []) N)[(d.succ : ℕ)]'(by
          simp [w706430.equations]) = (fr[d].1.mul [(false, [N + 1 + (d : ℕ)])]).v121055 fr[d].2 := by
        simp [w706430.equations]
      have hX : w066001 [(false, [N + 1 + (d : ℕ)])] = X (N + 1 + d) := by simp [v107705.val]
      rw [heq, (hrc d.succ).1, Fin.cons_succ, w520828 hL, w261197 hL, hX]

lemma w831161 {K : Type} [Field K] [CharZero K] (a B : ℕ) (ζ : ℕ → K)
    (ch : List ℕ) (hch : ∀ i ∈ ch, a ≤ i ∧ i < B) (w239411 : a ≤ B) (x : Fin ch.length → K)
    (hxz : ∀ j, x j * ζ ch[j] = 1)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) → ∃ j, x j ∈ O) :
    ∃ e P : v107705, e.v551558 a = true ∧ P.w692196 a ch = true ∧
      P.all (fun m => m.2.any (a ≤ ·)) = true ∧
      w066001 (e.v121055 P) ∈ supported ℤ (Set.Iio B) ∧ aeval ζ (w066001 (e.v121055 P)) = 0 := by
  classical
  obtain ⟨e₀, he₀, g, hg, w112245⟩ := w073522 (fun i : Fin a => ζ i) x
    (fun j => ζ ch[j]) hxz hcov
  set ι : Fin a ⊕ Fin ch.length → ℕ := Sum.elim (fun i => (i : ℕ)) fun j => ch[j]
  have hι : ζ ∘ ι = Sum.elim (fun i : Fin a => ζ i) fun j => ζ ch[j] := by
    funext i
    rcases i with i | i <;> rfl
  have w982093 : ∀ i ∈ (rename ι g).vars, i < a ∨ i ∈ ch := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename ι g hi)
    rcases k with k | k
    · exact Or.inl k.2
    · exact Or.inr (List.getElem_mem _)
  obtain ⟨re, w795422, w958846⟩ := w748166 hL (rename (Fin.val : Fin a → ℕ) e₀) a [] (by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ e₀ hi)
    exact Or.inl k.2)
  obtain ⟨w190416, w518737, w305692⟩ := v281767 hL (rename ι g)
  have w214431 : aeval ζ (w066001 re) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [w795422, aeval_rename]
    rfl
  have w198628 : aeval ζ (w066001 w190416) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [w518737, aeval_rename, hι, w112245]
  have w477261 : rename ι g ∈ Ideal.span (X '' Set.range fun j : Fin ch.length => ch[j]) := by
    have := Ideal.mem_map_of_mem (rename ι : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ) hg
    rw [Ideal.map_span] at this
    convert this using 2
    ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_and_eq_and, rename_X]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
  refine ⟨re, w190416, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [v107705.v551558, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨w958846, ?_⟩
    have : ¬ re.v450230 = true := by
      rw [w975827 hL]
      intro h0
      rw [h0, map_zero] at w214431
      exact he₀ w214431.symm
    simpa using this
  · simp only [v107705.w692196, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem]
    intro m hm i hi
    refine w982093 i ((mem_vars_iff_mem_support i).2 ⟨_, w305692 m hm, ?_⟩)
    simpa [Multiset.toFinsupp_support] using hi
  · simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    intro m hm
    obtain ⟨i, hi, hmi⟩ := (mem_ideal_span_X_image.1 w477261) _ (w305692 m hm)
    obtain ⟨j, rfl⟩ := hi
    refine ⟨ch[j], ?_, (hch _ (List.getElem_mem _)).1⟩
    have : (m.2 : Multiset ℕ).count ch[j] ≠ 0 := by simpa [Multiset.toFinsupp_apply] using hmi
    simpa using Multiset.count_ne_zero.1 this
  · rw [w520828 hL]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [w795422]
      exact supported_mono (Set.Iio_subset_Iio w239411) (w854087 e₀)
    · rw [w518737, mem_supported]
      intro i hi
      rcases w982093 i hi with h | h
      · exact lt_of_lt_of_le h w239411
      · exact (hch i h).2
  · rw [w520828 hL, map_sub, w214431, w198628, sub_self]

end w597469

end w439130.V.w052580.w033809
