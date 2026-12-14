import P.M31327

namespace w439130.v240138
open w563048.V IsLocalRing w150982 w814978

theorem w894375.w916149 {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [w523590 K L] (o : v921748 K L)
    (A : Finset (v921748 K L)) : ∃ x : L, x ≠ 0 ∧ ∀ Q ≠ o, Q.1 x ≤ 1 ∧ (Q ∈ A → Q.1 x < 1) := by
  classical
  set D : w385141 K L := Finsupp.single o ((w236986 K L : ℤ) + A.card) - ∑ Q ∈ A, v749107 Q with hD
  have := w199792 D
  have d : D.degree = w236986 K L := by simp [hD]
  obtain ⟨x, hx, x0⟩ := w731168 (D := D) (by omega)
  refine ⟨x, x0, fun Q ne => ?_⟩
  have e : D Q = -if Q ∈ A then 1 else 0 := by simp [hD, ne, Finsupp.single_apply]
  have := w459524.1 hx Q
  rw [e] at this
  refine ⟨this.trans ?_, fun a => this.trans_lt ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; split_ifs <;> omega
  · rw [← WithZero.exp_zero, WithZero.exp_lt_exp, ite_eq_left a]; omega

theorem w192436 (h : w008457) : v381901 := by
  classical
  intro K L _ _ _ _ _ _ W hW f hf S sub ⟨V₁, h₁⟩ cl
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  have fin := (h.closure K L W hW f hf).1.subset (Set.sdiff_subset (t := S))
  have : ∀ V : v005280 L W, ∃ P Q, v807956 W f (w404988 W Q) = v782116.v807956 ⟨V, P⟩ f := fun V => by
    obtain ⟨_, -⟩ := hV V
    obtain ⟨t, ht, -⟩ := w523590.ex (k := ResidueField W) (F := V.v760515)
    obtain ⟨P, -⟩ := w735181 ht
    exact ⟨P, (h.w354023 K L W hW f hf _ (hb ⟨V, P⟩).1 ((hb ⟨V, P⟩).2 f).1).2.1⟩
  choose P Q e using this
  refine sub.antisymm (Set.sdiff_eq_empty.1 (by_contra fun ne => ?_))
  obtain ⟨x, x0, hx⟩ := w894375.w916149 (Q V₁) (fin.toFinset.image Q)
  obtain ⟨a, a0, ⟨V, w575652, ev⟩, ha⟩ := v563462 fin (Set.nonempty_iff_ne_empty.2 ne) x0 fun V => (hV V).2.1 _
  obtain ⟨_, -⟩ := hV V
  have val : ∀ R : v921748 K L, R.1 (x / algebraMap K L a) = R.1 x := fun R => by rw [map_div₀, R.2.2 a a0, div_one]
  have off : ∀ p R, v807956 W f (w404988 W R) = v782116.v807956 ⟨V, p⟩ f → R ≠ Q V₁ := fun p R c d =>
    w575652.2 (cl ⟨V₁, P V₁⟩ ⟨V, p⟩ h₁ w575652.1 ((e V₁).symm.trans (d ▸ c)))
  have reg : ∀ p, x / algebraMap K L a ∈ v782116.v807956 ⟨V, p⟩ f := fun p =>
    h.locality K L W hW f hf _ (hb ⟨V, p⟩).1 ((hb ⟨V, p⟩).2 f).1 _
      (fun b m c => ha _ ⟨m, fun s => w575652.2 (cl b ⟨V, p⟩ s w575652.1 c)⟩) fun R c => val R ▸ (hx R (off p R c)).1
  have z : (Q V).1 (x / algebraMap K L a) < 1 := val _ ▸ (hx _ (off _ _ (e V))).2
    (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 w575652))
  have l := (((w830456 (hQ (Q V)).1 (hb ⟨V, P V⟩).1).1 (e V)) _ ((e V).ge (reg _))).2
    (((hQ (Q V)).2 _).2.2.2 ⟨z.le, by rw [((Q V).w406644 z.le).2 z, map_zero]; exact zero_lt_one⟩)
  obtain ⟨p, hp⟩ := w735181 (w380809 (P V) (V.w341591.2 (by
    rw [map_div₀, ev, div_self (by simpa using a0)])) (((hb ⟨V, P V⟩).2 _).2.2.1 l).2.ne)
  exact hp (((hb ⟨V, p⟩).2 _).2.1.1 (w033326 (hb ⟨V, p⟩).1 (reg p))).2

end w439130.v240138
