module
public import P.M03587
public import P.M45641

@[expose] public section

noncomputable section

namespace w387988.w206840

open w533159 MvPolynomial

variable {S : Set (EuclideanSpace ℝ (Fin 2))}

private theorem w355814 {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : Collinear ℝ {a, b, c}) :
    c ∈ w195465 (a 1 - b 1) (b 0 - a 0) ((a 1 - b 1) * a 0 + (b 0 - a 0) * a 1) := by
  obtain ⟨v, w573381⟩ := (collinear_iff_of_mem (Set.mem_insert a _)).1 h
  obtain ⟨r, hr⟩ := w573381 b (by simp)
  obtain ⟨s, hs⟩ := w573381 c (by simp)
  have hb : ∀ i, b i = r * v i + a i := fun i => by rw [hr]; simp
  have hc : ∀ i, c i = s * v i + a i := fun i => by rw [hs]; simp
  simp only [w195465, Set.mem_ofPred_eq, hb, hc]
  ring

private theorem w523337 {a b : EuclideanSpace ℝ (Fin 2)} (h : a ≠ b) :
    a 1 - b 1 ≠ 0 ∨ b 0 - a 0 ≠ 0 := by
  by_contra! h'
  exact h (PiLp.ext fun i => by fin_cases i <;> simp <;> linarith [h'.1, h'.2])

private theorem w996449 (hS : w377823 S) (hinf : S.Infinite)
    {a b c : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h : ¬ Collinear ℝ {a, b, c}) : ∃ g p, w387536 g S p := by
  have hab : a ≠ b := by rintro rfl; exact h (by simpa using collinear_pair ℝ a c)
  have hac : a ≠ c := by rintro rfl; exact h (by simpa [Set.insert_comm] using collinear_pair ℝ b a)
  have hbc : b ≠ c := by rintro rfl; exact h (by simpa using collinear_pair ℝ a b)
  have := (hinf.sdiff (Set.toFinite {a, b, c})).to_subtype
  let e := Infinite.natEmbedding (S \ {a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))
  let q : Fin 17 → EuclideanSpace ℝ (Fin 2) := fun i => e i
  have hq : ∀ i, q i ∈ S ∧ q i ≠ a ∧ q i ≠ b ∧ q i ≠ c := fun i => by
    have hi := (e i).2
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
    exact hi
  let p : Fin 20 → EuclideanSpace ℝ (Fin 2) := Fin.cons a (Fin.cons b (Fin.cons c q))
  have hpS : ∀ i, p i ∈ S := Set.range_subset_iff.1 <| by
    simp [p, Set.insert_subset_iff, Set.range_subset_iff, ha, hb, hc, fun i => (hq i).1]
  have hp : Function.Injective p := by
    refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_,
      Fin.cons_injective_iff.2 ⟨?_, fun i j hij => Fin.val_injective (e.injective
        (Subtype.val_injective hij))⟩⟩⟩ <;>
      simp [hab, hac, hbc, fun i => (hq i).2.1, fun i => (hq i).2.2.1,
        fun i => (hq i).2.2.2]
  choose t ht using fun i j => hS (p i) (hpS i) (p j) (hpS j)
  let g := Finset.univ.sup fun k : Fin 20 × Fin 20 => max (t k.1 k.2).num.natAbs (t k.1 k.2).den
  refine ⟨g, p, hS, ⟨hp, hpS, fun i j => ⟨t i j, ?_, ht i j⟩⟩, h⟩
  have hle : max (t i j).num.natAbs (t i j).den ≤ g :=
    Finset.le_sup (f := fun k : Fin 20 × Fin 20 => max (t k.1 k.2).num.natAbs (t k.1 k.2).den)
      (Finset.mem_univ (i, j))
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

private theorem w054018 (hS : w377823 S) (hinf : S.Infinite) :
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ S ⊆ w195465 a b c) ∨ ∃ g p, w387536 g S p := by
  obtain ⟨a, ha, b, hb, hab⟩ := hinf.nontrivial
  by_cases hc : ∃ c ∈ S, ¬ Collinear ℝ {a, b, c}
  · obtain ⟨c, hc, hcol⟩ := hc
    exact .inr (w996449 hS hinf ha hb hc hcol)
  · push Not at hc
    exact .inl ⟨_, _, _, w523337 hab,
      fun c hc' => w355814 (hc c hc')⟩

private theorem w028525 (hS : S.Finite) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ z ∈ S, eval (fun i => z i) P = 0 := by
  refine ⟨∏ z ∈ hS.toFinset, (X 0 - C (z 0)), Finset.prod_ne_zero_iff.2 fun z _ h0 => ?_,
    fun z hz => ?_⟩
  · simpa using congrArg (eval fun _ => z 0 + 1) h0
  · rw [map_prod]
    exact Finset.prod_eq_zero (hS.mem_toFinset.2 hz) (by simp)

private theorem w680873 {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hS : S ⊆ w195465 a b c) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ z ∈ S, eval (fun i => z i) P = 0 := by
  refine ⟨C a * X 0 + C b * X 1 - C c, fun h0 => ?_, fun z hz => ?_⟩
  · have h₀ := congrArg (eval ![0, 0]) h0
    have h₁ := congrArg (eval ![1, 0]) h0
    have h₂ := congrArg (eval ![0, 1]) h0
    simp at h₀ h₁ h₂
    rcases hab with ha | hb
    · exact ha (by linarith)
    · exact hb (by linarith)
  · have : a * z 0 + b * z 1 = c := hS hz
    simp [this]

theorem w395721 : w167813 := by
  refine fun B => ⟨fun hB S hS hinf => ?_, fun hB S hS => ?_⟩
  · rcases w054018 hS hinf with ⟨a, b, c, hab, hsub⟩ | ⟨g, p, hp⟩
    · exact .inl ⟨a, b, c, hab, by simp [Set.sdiff_eq_empty.2 hsub]⟩
    · rcases hB g S p hp with ⟨Γ, ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩, hΓ⟩ | hfin
      · exact .inl ⟨a, b, c, hab, hΓ⟩
      · exact .inr ⟨c, r, hr, hΓ⟩
      · simp [hinf.encard_eq] at hfin
  · rcases S.finite_or_infinite with hfin | hinf
    · exact w028525 hfin
    · rcases w054018 hS hinf with ⟨a, b, c, hab, hsub⟩ | ⟨g, p, hp⟩
      · exact w680873 hab hsub
      · obtain ⟨P, hP, -, w572634⟩ := hB g S p hp
        exact ⟨P, hP, w572634⟩

theorem w178308 : w059071 := by
  refine fun B => ⟨fun hB S hS hinf => ?_, fun hB S hS hd => ?_, fun hB S hS hinf => ?_⟩
  · rcases w054018 hS hinf with ⟨a, b, c, hab, hsub⟩ | ⟨g, p, hp⟩
    · exact .inl ⟨a, b, c, hab, by simp [Set.sdiff_eq_empty.2 hsub]⟩
    · rcases hB g S p hp with ⟨Γ, ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩, hΓ⟩ | hN
      · exact .inl ⟨a, b, c, hab, hΓ⟩
      · exact .inr ⟨c, r, hr, hΓ⟩
      · exact absurd (hN.v327114 (hp.2.1.1.ne (by decide : (0 : Fin 20) ≠ 1))) hinf
  · have hinf : S.Infinite := fun hf => by
      have h₁ := hf.isClosed.closure_eq
      rw [hd.closure_eq] at h₁
      exact Set.infinite_univ (h₁ ▸ hf)
    rcases w054018 hS hinf with ⟨a, b, c, hab, hsub⟩ | ⟨g, p, hp⟩
    · have hc : IsClosed (w195465 a b c) := isClosed_eq (by fun_prop) (by fun_prop)
      have hu : ∀ z, z ∈ w195465 a b c := fun z => hc.closure_subset_iff.2 hsub (hd z)
      have h₀ := hu !₂[0, 0]
      have h₁ := hu !₂[1, 0]
      have h₂ := hu !₂[0, 1]
      simp [w195465] at h₀ h₁ h₂
      rcases hab with ha | hb
      · exact ha (by linarith)
      · exact hb (by linarith)
    · obtain ⟨y, hy⟩ := hB g S p hp 0 1 one_pos
      obtain ⟨z, hz, w055033⟩ := hd.inter_open_nonempty _ Metric.isOpen_ball
        (Metric.nonempty_ball.2 (by positivity : (0 : ℝ) < 1 / (B g + 1)))
      exact (hy hz).2 w055033
  · rcases w054018 hS hinf with ⟨a, b, c, hab, hsub⟩ | ⟨g, p, hp⟩
    · exact .inl ⟨a, b, c, hab, by rwa [Set.inter_eq_left.2 hsub]⟩
    · have w489380 : p 0 ≠ p 1 := hp.2.1.1.ne (by decide)
      have w220781 : ∀ Γ, w166672 (B g) (S \ Γ) p → (S ∩ Γ).Infinite := fun Γ hN hfin =>
        hinf (by rw [← Set.inter_union_sdiff S Γ]; exact hfin.union (hN.v327114 w489380))
      rcases hB g S p hp with hN | ⟨Γ, ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩, -, hN⟩
      · exact absurd (hN.v327114 w489380) hinf
      · exact .inl ⟨a, b, c, hab, w220781 _ hN⟩
      · exact .inr ⟨c, r, hr, w220781 _ hN⟩

end w387988.w206840
