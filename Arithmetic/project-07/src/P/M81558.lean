module
public import P.M88718

@[expose] public section

noncomputable section

namespace w439130.v648205.w626428

open MvPolynomial

namespace w155619

def w126989 (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

def w112503 (f : w260135) (i j : ℕ) : ℚ := f.coeff (w126989 i j)

lemma w825126 (i j : ℕ) : w126989 i j 0 = i := by simp [w126989]

lemma w073071 (i j : ℕ) : w126989 i j 1 = j := by simp [w126989]

lemma w722873 (m : Fin 2 →₀ ℕ) : m = w126989 (m 0) (m 1) := by
  ext k; fin_cases k <;> simp [w126989]

lemma w242273 {f : w260135} (hf : f.totalDegree ≤ 2) {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ 2 := by
  have h := le_totalDegree hm
  have h2 : (m.sum fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp [Fin.sum_univ_two]
  omega

lemma w624797 {f : w260135} (hf : f.totalDegree ≤ 2) (x : Fin 2 → ℚ) :
    eval x f = w112503 f 2 0 * x 0 ^ 2 + w112503 f 1 1 * (x 0 * x 1) + w112503 f 0 2 * x 1 ^ 2 +
      w112503 f 1 0 * x 0 + w112503 f 0 1 * x 1 + w112503 f 0 0 := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => w126989 p.1 p.2) Set.univ := by
    intro p _ q _ h
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    simp only [w825126, w073071] at h0 h1
    exact Prod.ext h0 h1
  have hsub : f.support ⊆ ({(2, 0), (1, 1), (0, 2), (1, 0), (0, 1), (0, 0)} : Finset (ℕ × ℕ)).image
      (fun p => w126989 p.1 p.2) := by
    intro m hm
    have h := w242273 hf hm
    rw [Finset.mem_image]
    refine ⟨(m 0, m 1), ?_, (w722873 m).symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [eval_eq', Finset.sum_subset hsub, Finset.sum_image (fun p _ q _ h => hinj trivial trivial h)]
  · simp [Fin.prod_univ_two, w112503, w825126, w073071]
    ring
  · intro m _ hm
    rw [mem_support_iff, not_not] at hm
    simp [hm]

lemma w480491 {f : w260135} (hf : f.totalDegree ≤ 2) (h : w112503 f 2 0 = 0) :
    f.degreeOf 0 ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  have h2 := w242273 hf hm
  by_contra hc
  rw [mem_support_iff] at hm
  apply hm
  rw [w722873 m, show m 0 = 2 by omega, show m 1 = 0 by omega]
  exact h

def w381272 (w : ℚ) : w260135 ≃ₐ[ℚ] w260135 :=
  AlgEquiv.ofAlgHom (aeval ![C w * X 0 + X 1, X 0]) (aeval ![X 1, X 0 - C w * X 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

lemma w366607 (w : ℚ) (z : ℚ × ℚ) : w284285 (w381272 w) z = (w * z.1 + z.2, z.1) := by
  simp [w284285, w381272, ev]

lemma w859817 (w : ℚ) (f : w260135) (x : Fin 2 → ℚ) :
    eval x (w381272 w f) = eval ![w * x 0 + x 1, x 0] f := by
  have h1 : eval x (w381272 w f) = aeval x (aeval ![C w * X 0 + X 1, X 0] f) := rfl
  have h2 : (fun i => aeval x (![C w * X 0 + X 1, X 0] i)) = ![w * x 0 + x 1, x 0] := by
    funext i; fin_cases i <;> simp
  rw [h1, comp_aeval_apply, h2, aeval_eq_eval]


lemma w374558 (a b g : ℚ) : (C a * X 1 ^ 2 + C b * X 1 + C g : w260135).degreeOf 0 = 0 := by
  have hX : (X 1 : w260135).degreeOf 0 = 0 := by simp [degreeOf_X]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_add_le _ _ _).trans
    (max_le ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_)) (by simp))
  · refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
    simp [hX]
  · exact (degreeOf_C_mul_le _ _ _).trans hX.le

lemma w829759 (p q : w260135) (hp : p.degreeOf 0 = 0) (hq : q.degreeOf 0 = 0) :
    (X 0 * p + q).degreeOf 0 ≤ 1 := by
  refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_) (by omega))
  simp [hp]

lemma w248652 {f : w260135} {S : Set (ℚ × ℚ)} (hf : f.totalDegree ≤ 2) (hS : w386538 S) (w : ℚ)
    (hw : w112503 f 2 0 * w ^ 2 + w112503 f 1 1 * w + w112503 f 0 2 = 0) : w850933 f S := by
  refine ⟨w381272 w, 0, by simp [w366607], ?_, ?_⟩
  · have heq : w381272 w f = X 0 * (C (2 * w112503 f 2 0 * w + w112503 f 1 1) * X 1 +
          C (w112503 f 1 0 * w + w112503 f 0 1)) +
        (C (w112503 f 2 0) * X 1 ^ 2 + C (w112503 f 1 0) * X 1 + C (w112503 f 0 0)) := by
      apply MvPolynomial.funext
      intro x
      rw [w859817, w624797 hf]
      simp
      linear_combination x 0 ^ 2 * hw
    rw [heq]
    apply w829759 _ _ _ (w374558 _ _ _)
    have := w374558 0 (2 * w112503 f 2 0 * w + w112503 f 1 1)
      (w112503 f 1 0 * w + w112503 f 0 1)
    simpa using this
  · intro c hc
    obtain ⟨c', hc'⟩ := hS (|w| + 1)
    refine ⟨max c' c, fun t ht => ?_⟩
    have htc : c < t := lt_of_le_of_lt (le_max_right _ _) ht
    rw [w366607]
    apply hc'
    · calc |w * t + c| ≤ |w * t| + |c| := abs_add_le _ _
        _ = |w| * t + c := by rw [abs_mul, abs_of_pos (hc.trans htc), abs_of_pos hc]
        _ ≤ (|w| + 1) * t := by nlinarith
    · exact lt_of_le_of_lt (le_max_left _ _) ht

lemma w800602 {f : w260135} (hf : f.totalDegree ≤ 2) (ha : w112503 f 2 0 ≠ 0)
    (hD : ¬ IsSquare (w112503 f 1 1 ^ 2 - 4 * w112503 f 2 0 * w112503 f 0 2)) : v820467 f := by
  set a := w112503 f 2 0 with ha'
  set b := w112503 f 1 1 with hb'
  set c := w112503 f 0 2 with hc'
  set d := w112503 f 1 0 with hd'
  set e := w112503 f 0 1 with w681963
  set g := w112503 f 0 0 with hg'
  set D := b ^ 2 - 4 * a * c with w134855
  have hD0 : D ≠ 0 := fun h => hD ⟨0, by rw [h]; ring⟩
  have hden : (D.den : ℚ) ≠ 0 := by positivity
  have hnum : (D.num : ℚ) = D * D.den := (Rat.mul_den_eq_num D).symm
  set L := 4 * a * e - 2 * b * d with hL
  right
  refine ⟨C (2 * a) * X 0 + C b * X 1 + C d, C (1 / (D.den : ℚ)) * (X 1 - C (L / (2 * D))),
    D.num * D.den, 1 / (4 * a), (4 * a * g - d ^ 2 + L ^ 2 / (4 * D)) / (4 * a), ?_, ?_⟩
  · rintro ⟨r, hr⟩
    apply hD
    refine ⟨r / D.den, ?_⟩
    have hr' : (D.num : ℚ) * D.den = (r : ℚ) * r := by exact_mod_cast hr
    rw [hnum] at hr'
    field_simp
    linear_combination hr'
  · apply MvPolynomial.funext
    intro x
    rw [w624797 hf]
    simp only [map_add, map_mul, map_sub, eval_C, eval_X, map_pow]
    push_cast
    rw [hnum]
    field_simp
    rw [w134855, hL]
    ring

end w155619

open w155619 in
theorem w226569 : v394406 := by
  intro f S hf hS
  by_cases ha : w112503 f 2 0 = 0
  · exact Or.inr (Or.inr (w480491 hf ha))
  by_cases hD : IsSquare (w112503 f 1 1 ^ 2 - 4 * w112503 f 2 0 * w112503 f 0 2)
  · obtain ⟨r, hr⟩ := hD
    refine Or.inl (w248652 hf hS ((r - w112503 f 1 1) / (2 * w112503 f 2 0)) ?_)
    field_simp
    linear_combination (-1 : ℚ) * hr
  · exact Or.inr (Or.inl (w800602 hf ha hD))
end w439130.v648205.w626428
