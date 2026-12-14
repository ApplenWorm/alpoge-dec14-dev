module
public import P.M54454
public import P.M98661
public import P.M20649
public import P.M68148

@[expose] public section

noncomputable section

open w357961 w563048.V w655421 Polynomial IntermediateField Module w439130.w250134.w274735 w439130.V.w618655
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

theorem w577912.w776169.w830760 {s : w119141} {ψ φ A : Type} [CommRing A] {t : w577912 s ψ φ A}
    {c : w695717 s ψ φ} {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} (h : t.w776169 c) (hT : w177396)
    (hs : s.w841495 (G^[i] b)) (hc : c.w841495 (G^[i] b)) (w795580 : t.w841495 (w900740 A) (G^[i] b)) :
    w105708 (G^[i + 60] b) (t.v135461 c) (t.v490912 c) := by
  classical
  have hP : ∀ f, ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : w962455 s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∃ r ∈ w714333 p ((t.pair f).v135461 t.base (c.first f) c.power) (k * p),
        ∀ (x : w281707 p A) (C : w574486 t.base x), C.w309539 j j' m = r x := fun f =>
    (h.pair f).w136241 hG c.power_pos hc.power hs w795580.base (w795580.pair f)
  choose w117922 w299830 w967363 using hP
  obtain ⟨w122443, w954669, w602379⟩ := h.w856619 hG hT hs hc w795580
  have hg := s.σ.two_le
  have w243701 : s.σ.w095456 ≤ G^[i + 60] b := hG.up (hs.model.w292778 hG) (by omega)
  have w379275 : 4 * (8 * s.σ.g - 8) + 2 ≤ G^[i + 60] b := by
    have e1 : 4 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
      hG.v904578 (hG.v764192 (i := i + 1) (by norm_num)) (w462098 hG hs.model.w236986)
    have e2 : 2 ≤ G^[i + 4] b := hG.v764192 (i := i + 2) (by norm_num)
    exact hG.up (hG.v707039 e1 e2) (by omega)
  have w040200 : w122443 ≤ G^[i + 60] b := hG.up w954669 (by omega)
  have hKP : ∀ f, w117922 f + 1 ≤ G^[i + 60] b := fun f => hG.up (hG.v749740 (w299830 f)) (by omega)
  intro p _ hp x₀
  have hpd : s.σ.w095456 < p := lt_of_le_of_lt w243701 hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt w379275 hp
  have hpT : w122443 < p := lt_of_le_of_lt w040200 hp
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
      calc p * 1 + w117922 f * p = (w117922 f + 1) * p := by ring
        _ ≤ G^[i + 60] b * p := Nat.mul_le_mul_right          p (hKP f)
    · rw [show t.v490912 c (.inl f) = t.base.w622650 from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.w622650 t.base.U, h.base.w640317, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := w602379 p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    exact ⟨r, w251555 subset_rfl (Nat.mul_le_mul_right p w040200) hr, hrx⟩

end w439130.w250134
