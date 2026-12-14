module
public import P.M25259
public import P.M51258

@[expose] public section

noncomputable section

open w357961 w563048.V w655421 Polynomial IntermediateField Module w439130.w250134.w274735
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

theorem w577912.w776169.w911727 {s : w119141} {ψ φ A : Type} [Finite ψ] [Finite φ] [CommRing A]
    {t : w577912 s ψ φ A} {c : w695717 s ψ φ} (h : t.w776169 c) (hT : w177396) :
    w302953 (t.v135461 c) (t.v490912 c) := by
  classical
  have hP : ∀ f, ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : w962455 s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ w714333 p ((t.pair f).v135461 t.base (c.first f) c.power) (k * p), ∀ (x : w281707 p A)
        (C : w574486 t.base x), C.w309539 i j m = r x := fun f => (h.pair f).w261796 c.power_pos
  choose w117922 w967363 using hP
  obtain ⟨w122443, w602379⟩ := h.w095528 hT
  let _ : Fintype ψ := Fintype.ofFinite ψ
  have hg := s.σ.two_le
  refine ⟨max s.σ.w095456 (max (4 * (8 * s.σ.g - 8) + 2) (max w122443 (Finset.univ.sup w117922 + 1))), ?_⟩
  intro p _ hp x₀
  have hpd : s.σ.w095456 < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp
  have hpT : w122443 < p := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  have hpP : Finset.univ.sup w117922 + 1 < p :=
    lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  set K := max s.σ.w095456 (max (4 * (8 * s.σ.g - 8) + 2) (max w122443 (Finset.univ.sup w117922 + 1))) with hK
  obtain ⟨m, j, h1, h2, h3, h4⟩ :=
    w508460 (n := 4 * (8 * s.σ.g - 8)) (p := p) (by omega) (by omega)
  let w : v413650 s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  let C : ∀ x : w281707 p A, w574486 t.base x := fun x => Classical.choice (h.base.w305595 hpd x)
  obtain ⟨a, ha⟩ := (C x₀).w462000 h.base c.w296523 w (m := m) h1 h2
  refine ⟨fun x => (C x).w309539 c.w296523 ⟨w, a⟩ m, ha, ?_⟩
  rintro (f | f)
  · obtain ⟨r, hr, hrx⟩ := w967363 f p c.w296523 ⟨w, a⟩ m h2
    refine ⟨v545052 p t.base.U ^ p * r, ?_, ?_⟩
    · have hU : t.base.U ∈ t.v135461 c (.inl f) := Set.mem_insert _ _
      have hmem := w346921 (w115614 (w952718 (p := p) hU) p) hr
      refine w251555 subset_rfl ?_ hmem
      have hf : w117922 f ≤ Finset.univ.sup w117922 := Finset.le_sup (Finset.mem_univ f)
      have hk : w117922 f + 1 ≤ K := by
        rw [hK]
        exact (Nat.add_le_add_right hf 1).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      calc p * 1 + w117922 f * p = (w117922 f + 1) * p := by ring
        _ ≤ K * p := Nat.mul_le_mul_right p hk
    · rw [show t.v490912 c (.inl f) = t.base.w622650 from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.w622650 t.base.U, h.base.w640317, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := w602379 p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    have hk : w122443 ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨r, w251555 subset_rfl (Nat.mul_le_mul_right p hk) hr, hrx⟩

end w439130.w250134
