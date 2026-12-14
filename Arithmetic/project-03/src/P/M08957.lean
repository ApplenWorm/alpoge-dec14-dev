module
public import P.M41602
public import P.M09900
public import P.M70502
public import P.M75771
public import P.M85791

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [w523590 k L]

theorem w498830 {io : Type} [Fintype io] {A : w385141 k L} {n n₀ c : ℕ} (hA : A.degree = n)
    (hg : 2 * w236986 k L + 1 ≤ n) (hc : w368040 k c) (w621878 : n₀ * n + n ≤ c) {e : io → L}
    (he : Submodule.span k (Set.range e) = w169090 A) (T : Finset (v921748 k L)) (hT : T.Nonempty)
    (hcard : T.card ≤ n₀) {s₀ : L} (hs₀ : s₀ ∈ w169090 A) (hex : ∀ P ∈ T, w279540 A s₀ P) :
    ∃ (la₁ la₂ : io → Fin (c + 1)) (G : k[X][Y]),
      w788771 A ![s₀, w807636 e la₁, w807636 e la₂] G ∧
        ∀ P ∈ T, w966096 (w807636 e la₁ / s₀) (w807636 e la₂ / s₀) G P := by
  classical
  have w817546 : 2 * (w236986 k L : ℤ) + 1 ≤ A.degree := by rw [hA]; exact_mod_cast hg
  obtain ⟨P₀, hP₀⟩ := hT
  have hs0 : s₀ ≠ 0 := (hex P₀ hP₀).v915263
  have hmem : ∀ la : io → Fin (c + 1), w807636 e la ∈ w169090 A := fun la => he ▸ w060966 e la
  have hlt : ∀ {P : v921748 k L} {f : L}, w279540 A s₀ P → P.1 f < 1 →
      P.1 (f * s₀) < WithZero.exp (A P) := fun h hf => by
    rw [map_mul, h]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 WithZero.exp_ne_zero) hf
  have hle : ∀ {P : v921748 k L} {t : L}, w279540 A s₀ P → t ∈ w169090 A → P.1 (t / s₀) ≤ 1 := by
    intro P t h ht
    have := w459524.1 ht P
    rw [← h, ← div_mul_cancel₀ t hs0, map_mul] at this
    exact (mul_le_iff_le_one_left (zero_lt_iff.2 (by rw [h]; exact WithZero.exp_ne_zero))).1 this
  have hsub : ∀ {D : w385141 k L} {P : v921748 k L} {f : L}, f ∈ w169090 D → P.1 f < WithZero.exp (D P) →
      f ∈ w169090 (D - v749107 P) := fun hf h => by
    by_contra h'
    exact h.ne ((w353837 hf).2 h')
  have w157548 : ∀ (t : L) (b : k), t - b • s₀ = (t / s₀ - algebraMap k L b) * s₀ := fun t b => by
    rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ t hs0]
  have w239453 : ∀ b : k, b • s₀ ∈ (k ∙ s₀) := fun b =>
    Submodule.smul_mem _ b (Submodule.mem_span_singleton_self s₀)
  have hsup : ∀ P Q : v921748 k L, ¬w169090 A ≤ (k ∙ s₀) ⊔ w169090 (A - v749107 P - v749107 Q) := fun P Q h => by
    have h1 := Submodule.finrank_mono h
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (k ∙ s₀) (w169090 (A - v749107 P - v749107 Q))
    have h3 := w344039 w817546 P Q
    rw [finrank_span_singleton hs0] at h2
    unfold v750528 at h3
    omega
  have w167635 : ∀ Q : v921748 k L, ¬w169090 A ≤ w169090 (A - v749107 Q) := fun Q h => by
    have h1 := Submodule.finrank_mono h
    have hQ : (v749107 Q : w385141 k L).degree = 1 := Finsupp.degree_single Q 1
    have h2 := w691504 (D := A) (by omega)
    have h3 := w691504 (D := A - v749107 Q) (by rw [map_sub]; omega)
    rw [map_sub] at h3
    unfold v750528 at h2 h3
    omega
  obtain ⟨Z₀, w632831, w901225⟩ := w869521 hs₀ hs0
  have hn₀ : n₀ ≤ n₀ * n := Nat.le_mul_of_pos_right n₀ (by omega)
  obtain ⟨la₁, w494541⟩ := w809020 hc e (Z₀.disjSum T)
    (by rw [Finset.card_disjSum]; omega)
    (Sum.elim (fun Q => w169090 (A - v749107 Q)) fun P => (k ∙ s₀) ⊔ w169090 (A - v749107 P - v749107 P))
    (by rintro (Q | P) - <;> rw [he]; exacts [w167635 Q, hsup P P])
  set s₁ := w807636 e la₁
  have w952356 : ∀ P ∈ T, s₁ ∉ (k ∙ s₀) ⊔ w169090 (A - v749107 P - v749107 P) := fun P hP =>
    w494541 (.inr P) (Finset.inr_mem_disjSum.2 hP)
  have w559697 : ∀ P, w279540 A s₀ P ∨ w279540 A s₁ P := fun P => by
    by_cases h : w279540 A s₀ P
    · exact .inl h
    · exact .inr ((w353837 (hmem la₁)).2
        (w494541 (.inl P) (Finset.inl_mem_disjSum.2 ((w901225 P).2 h))))
  set a : v921748 k L → k := fun P => P.ev (s₁ / s₀)
  have hd : ∀ P, s₁ - a P • s₀ ∈ w169090 A := fun P => sub_mem (hmem la₁) (Submodule.smul_mem _ _ hs₀)
  have w579870 : ∀ P ∈ T, s₁ - a P • s₀ ≠ 0 := fun P hP h => w952356 P hP <| by
    rw [sub_eq_zero.1 h]
    exact Submodule.mem_sup_left (w239453 _)
  have hx1 : ∀ P ∈ T, P.v121985 (s₁ / s₀ - algebraMap k L (a P)) = 1 := fun P hP => by
    have w474289 : P.1 (s₁ - a P • s₀) < WithZero.exp (A P) := by
      rw [w157548]
      exact hlt (hex P hP) (P.w350113 (hle (hex P hP) (hmem la₁)))
    have hnot : s₁ - a P • s₀ ∉ w169090 (A - v749107 P - v749107 P) := fun h => w952356 P hP <|
      Submodule.mem_sup.2 ⟨_, w239453 (a P), _, h, add_sub_cancel _ _⟩
    have h := (w788324 (w579870 P hP)).1 (w893083 (hsub (hd P) w474289) hnot)
    have w713276 : s₁ / s₀ - algebraMap k L (a P) ≠ 0 := fun h' => w579870 P hP (by rw [w157548, h', zero_mul])
    rw [w157548, P.v232594 w713276 hs0, (w788324 hs0).1 (hex P hP)] at h
    simp at h
    omega
  have : ∀ P, ∃ Z : Finset (v921748 k L), P ∈ T →
      (Z.card : ℤ) ≤ A.degree ∧ ∀ Q, Q ∈ Z ↔ ¬w279540 A (s₁ - a P • s₀) Q := fun P =>
    if hP : P ∈ T then (w869521 (hd P) (w579870 P hP)).imp fun _ w512847 _ => w512847
    else ⟨∅, fun h => (hP h).elim⟩
  choose Z w512847 using this
  obtain ⟨la₂, w234826⟩ := w809020 hc e (T.sigma Z)
    (by
      have h := Finset.sum_le_card_nsmul T (fun P => (Z P).card) n fun P hP => by
        have := (w512847 P hP).1; omega
      rw [Finset.card_sigma]
      have := Nat.mul_le_mul_right n hcard
      rw [smul_eq_mul] at h
      omega)
    (fun j => (k ∙ s₀) ⊔ w169090 (A - v749107 j.1 - v749107 j.2)) fun j _ => by rw [he]; exact hsup _ _
  set s₂ := w807636 e la₂
  set b : v921748 k L → k := fun P => P.ev (s₂ / s₀)
  have hy1 : ∀ P ∈ T, P.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 := fun P hP =>
    P.w350113 (hle (hex P hP) (hmem la₂))
  have hsep : ∀ P ∈ T, ∀ Q : v921748 k L, Q.1 (s₁ / s₀ - algebraMap k L (a P)) < 1 →
      Q.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 → Q = P := by
    intro P hP Q hx hy
    by_contra hQP
    have w307765 : w279540 A s₀ Q := by
      rcases w559697 Q with h | h
      · exact h
      have hle₁ : Q.1 (s₁ / s₀) ≤ 1 := by
        rw [← sub_add_cancel (s₁ / s₀) (algebraMap k L (a P))]
        exact Q.1.map_add_le hx.le ((Q.w866371 _).1 (Q.w621130 _).ge)
      have : Q.1 s₁ ≤ Q.1 s₀ := by
        rw [← div_mul_cancel₀ s₁ hs0, map_mul]
        exact mul_le_of_le_one_left' hle₁
      exact le_antisymm (w459524.1 hs₀ Q) (h.symm.trans_le this)
    have w692474 : Q ∈ Z P := ((w512847 P hP).2 Q).2 fun h => (hlt w307765 hx).ne (by rw [← w157548]; exact h)
    refine w234826 ⟨P, Q⟩ (Finset.mem_sigma.2 ⟨hP, w692474⟩) <|
      Submodule.mem_sup.2 ⟨_, w239453 (b P), _, ?_, add_sub_cancel _ _⟩
    have hP' := hsub (sub_mem (hmem la₂) (Submodule.smul_mem _ (b P) hs₀))
      (by rw [w157548]; exact hlt (hex P hP) (hy1 P hP))
    refine hsub hP' ?_
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero, w157548]
    exact hlt w307765 hy
  have hX : w125730 ![s₀, s₁, s₂] = s₁ / s₀ := rfl
  have w003287 : w449565 A ![s₀, s₁, s₂] :=
    { mem := fun i => by fin_cases i <;> simp [hs₀] <;> exact hmem _
      free := w559697
      transcendental := w148549.2 fun ⟨c', hc'⟩ => by
        have h := hx1 P₀ hP₀
        rw [← hX, ← hc', ← map_sub, v921748.w621130] at h
        exact zero_ne_one h
      w477668 := w961978  P₀ (hx1 P₀ hP₀) (hy1 P₀ hP₀) (hsep P₀ hP₀) }
  obtain ⟨G, hG⟩ := w003287.w926467 (by
    rw [hA, Int.cast_natCast]
    exact hc n (by omega) (by omega))
  exact ⟨la₁, la₂, G, hG, fun P hP =>
    hG.w284285.w262309 P (hx1 P hP) (hy1 P hP) (hsep P hP)⟩

end w439130.w250134
