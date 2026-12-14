import P.M96740

open Filter Topology

namespace w439130.w705092.w823593

variable {d : ℕ}

private noncomputable def w034735 (R : v352400 d) (a : ℝ) (b : v114827 d) : Finset (Fin d) :=
  {i | (R.y b i).re < a}

private lemma w288451 (R : v352400 d) (a : ℝ) (b : v114827 d) {p q : Fin d}
    (hp : p ∈ w034735 R a b) (hqp : q < p) : q ∈ w034735 R a b := by
  simp only [w034735, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have h := (Prod.Lex.lt_iff' (α := ℝ) (β := ℝ)).1 (R.sorted b hqp)
  exact lt_of_le_of_lt h.1 hp

private lemma w871613 {S T : Finset (Fin d)}
    (hS : ∀ p ∈ S, ∀ q, q < p → q ∈ S) (hT : ∀ p ∈ T, ∀ q, q < p → q ∈ T)
    (hc : S.card = T.card) : S = T := by
  have w446516 : S ⊆ T ∨ T ⊆ S := by
    by_contra h
    simp only [not_or, Finset.not_subset] at h
    obtain ⟨⟨s, hsS, w941848⟩, ⟨t, htT, htS⟩⟩ := h
    rcases lt_trichotomy s t with hst | rfl | w082701
    · exact w941848 (hT t htT s hst)
    · exact w941848 htT
    · exact htS (hS s hsS t w082701)
  rcases w446516 with h | h
  · exact Finset.eq_of_subset_of_card_le h hc.ge
  · exact (Finset.eq_of_subset_of_card_le h hc.le).symm

private lemma w437424 (R : v352400 d) (x : ℝ → v114827 d) (a : ℝ)
    (hx : Continuous x) (ha : ∀ θ i, (R.y (x θ) i).re ≠ a) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝 θ, (w034735 R a (x θ)).map (R.π (x θ) (x θ')).toEmbedding =
      w034735 R a (x θ') := by
  have hi : ∀ i, ∀ᶠ θ' in 𝓝 θ,
      ((R.y (x θ) i).re < a ↔ (R.y (x θ') (R.π (x θ) (x θ') i)).re < a) := by
    intro i
    have ht : Tendsto (fun θ' => (R.y (x θ') (R.π (x θ) (x θ') i)).re) (𝓝 θ)
        (𝓝 (R.y (x θ) i).re) :=
      (Complex.continuous_re.tendsto _).comp ((R.w305471 (x θ) i).comp (hx.tendsto θ))
    rcases (ha θ i).lt_or_gt with h | h
    · filter_upwards [ht.eventually_lt_const h] with θ' h'
      exact iff_of_true h h'
    · filter_upwards [ht.eventually_const_lt h] with θ' h'
      exact iff_of_false (not_lt.2 h.le) (not_lt.2 h'.le)
  filter_upwards [Filter.eventually_all.2 hi] with θ' h
  ext j
  rw [Finset.mem_map_equiv]
  simp only [w034735, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h, Equiv.apply_symm_apply]

private lemma w587944 (R : v352400 d) (x : ℝ → v114827 d) (a : ℝ)
    (hx : Continuous x) (ha : ∀ θ i, (R.y (x θ) i).re ≠ a) (θ : ℝ) :
    w034735 R a (x θ) = w034735 R a (x 0) := by
  have hlc : IsLocallyConstant fun θ => w034735 R a (x θ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    filter_upwards [w437424 R x a hx ha θ] with θ' h
    refine w871613 (fun p hp q hq => w288451 R a _ hp hq)
      (fun p hp q hq => w288451 R a _ hp hq) ?_
    rw [← h, Finset.card_map]
  exact hlc.apply_eq_of_preconnectedSpace θ 0

private lemma w404482 (R : v352400 d) (x : ℝ → v114827 d) (f : ℝ → MulAut (Order.v895175 d))
    (c : Order.v895175 d) (hf : v339536 R.K x f) (h0 : f 0 = 1)
    (hK : ∀ θ, ∀ᶠ θ' in 𝓝 θ, R.K (x θ) (x θ') c = c) (θ : ℝ) : f θ c = c := by
  have hlc : IsLocallyConstant fun θ => (f θ c = c) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    filter_upwards [hf θ, hK θ] with θ' h1 h2
    rw [h1, MulAut.mul_apply]
    exact propext ⟨fun h => (R.K _ _).injective (h.trans h2.symm), fun h => by rw [h, h2]⟩
  have := hlc.apply_eq_of_preconnectedSpace θ 0
  rw [this, h0]
  rfl

theorem w628460 : w636955 := by
  intro d R x a g hx ha hg
  obtain ⟨f, hf, h0, h2π⟩ := hg
  subst h2π
  refine ⟨w404482 R x f _ hf h0 (fun θ => Filter.Eventually.of_forall fun θ' => ?_) _,
    w404482 R x f _ hf h0 (fun θ => ?_) _⟩
  · rw [R.low _ _ Finset.univ (fun p _ q hq => absurd (Finset.mem_univ q) hq),
      Finset.map_univ_equiv]
  · filter_upwards [w437424 R x a hx ha θ] with θ' h
    have hθ := w587944 R x a hx ha θ
    have w425588 := w587944 R x a hx ha θ'
    have e : ({i | (R.y (x 0) i).re < a} : Finset (Fin d)) = w034735 R a (x θ) := hθ.symm
    rw [e, R.low _ _ _ (fun p hp q hq hqp => absurd (w288451 R a _ hp hqp) hq), h,
      w425588, hθ]

end w439130.w705092.w823593
