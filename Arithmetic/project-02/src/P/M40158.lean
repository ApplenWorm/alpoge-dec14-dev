import P.M89562

noncomputable section
namespace w439130.v240138
namespace w126350
open w563048.V Module IsLocalRing IntermediateField
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem w626408 {M : Type} [AddCommMonoid M] [Fintype ↥(w037300 W f)] (g : v005280 L W → M) :
    ∑ᶠ V ∈ w037300 W f, g V = ∑ V : ↥(w037300 W f), g V.1 := by
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

theorem w106864 {k ι : Type} [Field k] [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] (h : ∀ i, FiniteDimensional k (M i)) :
    finrank k (∀ i, M i) = ∑ i, finrank k (M i) := Module.finrank_pi_fintype k

def w889208 (c : w590459 W f) : w229605 c →ₗ[ResidueField W] ((V : ↥(w037300 W f)) → V.1.v760515) :=
  LinearMap.pi fun V => (w169090 (c.E V.1)).subtype.comp (LinearMap.proj V)

variable [IsAlgClosed (ResidueField W)] [∀ V : v005280 L W, w523590 (ResidueField W) V.v760515]

theorem v285144 (c : w590459 W f) (N : Finset (v782116 L W)) (hN : ∀ b ∈ N, b.1 ∈ w037300 W f)
    [Fintype ↥(w037300 W f)] {n : ℕ} (y : Fin n → ∀ V : v005280 L W, V.v760515) (hy : ∀ i, c.w650763 (y i))
    (hi : LinearIndependent (ResidueField W) fun i (V : w037300 W f) => y i V.1) :
    n ≤ finrank (ResidueField W) ((w056596 f N).comap (w114991 c N hN)) := by
  let z : Fin n → w229605 c := fun i V => ⟨y i V.1, (hy i).1 V.1 V.2⟩
  have hz : ∀ i, z i ∈ (w056596 f N).comap (w114991 c N hN) := fun i b b' e => by
    rw [w114573, w114573]
    exact (hy i).2 b.1 b'.1 (hN _ b.2) (hN _ b'.2) e
  have h1 : LinearIndependent (ResidueField W) z := LinearIndependent.of_comp (w889208 c) hi
  have h2 : LinearIndependent (ResidueField W)
      fun i => (⟨z i, hz i⟩ : ↥((w056596 f N).comap (w114991 c N hN))) :=
    LinearIndependent.of_comp ((w056596 f N).comap (w114991 c N hN)).subtype h1
  simpa using h2.fintype_card_le_finrank

variable [CharZero (ResidueField W)]

theorem w042375 (w513829 : w090445) (c : w590459 W f) (N : Finset (v782116 L W)) (hN : ∀ b ∈ N, b.1 ∈ w037300 W f)
    [Fintype ↥(w037300 W f)] (hd : ∀ V ∈ w037300 W f, 2 * V.g - 1 + (N.card : ℤ) ≤ (c.E V).degree) :
    (finrank (ResidueField W) ((w056596 f N).comap (w114991 c N hN)) : ℤ) + ∑ V : ↥(w037300 W f), (V.1.g - 1) + N.card ≤
      ∑ V : ↥(w037300 W f), (c.E V.1).degree + (N.image fun b => b.v807956 f).card := by
  have hr : LinearMap.range (w114991 c N hN) ⊔ w056596 f N = ⊤ := by
    refine eq_top_iff.2 fun v _ => Submodule.mem_sup_left ?_
    refine w272922 w513829 c N hN Set.univ (fun V hV _ => ?_) v fun b hb => absurd (Set.mem_univ _) hb
    have h1 := hd V hV
    have h2 := Finset.card_filter_le N fun b => b.1 = V
    omega
  have h1 := v655071 (w114991 c N hN) (w056596 f N) hr
  have h2 := w398575 f N
  have h3 : finrank (ResidueField W) (↥N → ResidueField W) = N.card := by simp
  have h4 : finrank (ResidueField W) (w229605 c) = ∑ V : ↥(w037300 W f), v750528 (c.E V.1) :=
    w106864 (fun V : ↥(w037300 W f) => ↥(w169090 (c.E V.1))) fun _ => inferInstance
  have h5 : ((∑ V : ↥(w037300 W f), v750528 (c.E V.1) : ℕ) : ℤ) + ∑ V : ↥(w037300 W f), (V.1.g - 1) =
      ∑ V : ↥(w037300 W f), (c.E V.1).degree := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    have a := hd V.1 V.2
    have e : V.1.g = w236986 (ResidueField W) V.1.v760515 := rfl
    have := (w513829 (ResidueField W) V.1.v760515).1 (c.E V.1) (by omega)
    omega
  omega

end w126350
open w126350 w563048.V Module IsLocalRing IntermediateField
open scoped Classical

theorem w196226 (h : w717710) : w881224 := by
  intro K L _ _ _ _ _ _ W hW f hf c N hN
  obtain ⟨hA, hC, hV, -⟩ := h.basic K L W hW
  have := fun V : v005280 L W => (hV V).1
  have : Fintype ↥(w037300 W f) := (h.closure K L W hW f hf).1.fintype
  obtain ⟨hS, ⟨p, -, w184345, pE⟩, hT⟩ := h.sections K L W hW f hf
  have hF := (h.frame K L W hW f hf).1
  have tr : ∀ V ∈ w037300 W f, Transcendental (ResidueField W) (V.v040221 f) := fun V hm => ((hV V).2.2.1 f).1 hm
  have pd : ∀ V ∈ w037300 W f, (p.E V).degree = finrank (ResidueField W)⟮V.v040221 f⟯ V.v760515 := fun V hm => by
    rw [pE V hm, w674317 (tr V hm)]
  have p1 : ∀ V ∈ w037300 W f, 1 ≤ (p.E V).degree := fun V hm => by
    rw [pd V hm]
    have := w275895 (tr V hm)
    exact_mod_cast finrank_pos
  have w603763 : ∑ V : ↥(w037300 W f), (p.E V.1).degree = p.D.degree := by
    rw [w184345, w674317 hf, ← hF, w626408, Nat.cast_sum]
    exact Finset.sum_congr rfl fun V _ => pd V.1 V.2
  obtain ⟨n, n0, hn⟩ : ∃ n : ℤ, 0 ≤ n ∧ ∀ V ∈ w037300 W f, 2 * V.g - 1 + (N.card : ℤ) - (c.E V).degree ≤ n := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun V : ↥(w037300 W f) =>
      2 * V.1.g - 1 + (N.card : ℤ) - (c.E V.1).degree).bddAbove
    exact ⟨max m 0, le_max_right _ _, fun V hm' => (hm ⟨⟨V, hm'⟩, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨d, -, w577489, w544493⟩ := hT c p n
  have de : ∀ V, (d.E V).degree = (c.E V).degree + n * (p.E V).degree := fun V => by
    rw [w544493, map_add, map_zsmul, smul_eq_mul]
  have w396367 : d.D.degree = c.D.degree + n * p.D.degree := by rw [w577489, map_add, map_zsmul, smul_eq_mul]
  have h1 := w042375 h.w515110 d N hN fun V hm => by
    have a := hn V hm
    have b := mul_le_mul_of_nonneg_left (p1 V hm) n0
    rw [de]
    linarith
  obtain ⟨e, -, -, w070244, w410163⟩ := h.lattice K L W hW f hf (w169090 d.D) inferInstance
  have he : ∀ i, w130144 W.toSubring e (e i) := fun i =>
    ⟨Pi.single i 1, fun j => by
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same]; exact one_mem _
      · rw [Pi.single_eq_of_ne hj]; exact zero_mem _, by simp [Pi.single_apply]⟩
  have h2 := v285144 d N hN (fun i V => V.v040221 (e i))
    (fun i => ((hS d).2 (e i) ((w410163 _).1 (he i)).1 ((w410163 _).1 (he i)).2).2) w070244
  have h3 := w199792 d.D
  have h4 : ∑ V : ↥(w037300 W f), (d.E V.1).degree =
      ∑ V : ↥(w037300 W f), (c.E V.1).degree + n * p.D.degree := by
    rw [← w603763, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun V _ => de V.1
  have h5 : (v750528 d.D : ℤ) ≤ finrank (ResidueField W) ((w056596 f N).comap (w114991 d N hN)) := by exact_mod_cast h2
  rw [w626408, w626408]
  linarith

end w439130.v240138
