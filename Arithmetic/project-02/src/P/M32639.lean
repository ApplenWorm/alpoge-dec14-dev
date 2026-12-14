import P.M84505

namespace w439130.v240138.w692647
open w563048.V IsLocalRing WithZero
open scoped Classical
namespace w283264
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → v921748 K L}

theorem w714217 (ν : w984841 W f Q) (V : v005280 L W) : ν.v259673 V ≤ ν.w156835 V := by
  unfold w984841.w156835; omega

theorem w761152 (ν : w984841 W f Q) (i : Fin m) : ν.v259673 (ν.w538610 i).1 < ν.w156835 (ν.w538610 i).1 := by
  have : 0 < (Finset.univ.filter fun j => (ν.w538610 j).1 = (ν.w538610 i).1).card := Finset.card_pos.2 ⟨i, by simp⟩
  unfold w984841.w156835; omega

variable [IsAlgClosed K] [CharZero K] [w523590 K L]

theorem v532100 (h : w550261) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : w984841 W f Q) (w641148 : 3 < 2 * w236986 K L + m)
    {V₀ : v005280 L W} (h₀ : V₀ ∈ w037300 W f) (wt : 2 * V₀.g - 2 + ν.w156835 V₀ ≤ 1) (lt : ν.v259673 V₀ < ν.w156835 V₀) :
    V₀.g = 0 ∧ ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.v807956 f = a'.v807956 f → a = a' := by
  have two := (h.exact K L W hW f m Q ν).2.1
  have w361913 := ν.count
  obtain ⟨b, b', hb, mb', l, w011662⟩ : ∃ b b' : v782116 L W, b.1 = V₀ ∧ b'.1 ∈ w037300 W f ∧ b.v807956 f = b'.v807956 f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    rw [w984841.w156835, w984841.v259673, Finset.filter_true_of_mem fun b a => show b.1 = V₀ from e.ge (ν.on b a),
      Finset.filter_true_of_mem fun j _ => show (ν.w538610 j).1 = V₀ from e.ge (ν.w256846 j), Finset.card_univ,
      Fintype.card_fin] at wt
    rw [← e, finsum_mem_singleton] at w361913
    omega
  have ne : b ≠ b' := fun e => w011662 (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  unfold w984841.v259673 at lt
  set A := ν.N.filter fun b => b.1 = V₀
  have w636913 : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have w427540 := (w636913 b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, w427540⟩
  have : 0 ≤ V₀.g := Int.natCast_nonneg _
  refine ⟨by omega, fun c a c' a' p p' q => by_contra fun n => ?_⟩
  have key : ∀ d ∈ ν.N, d.1 = V₀ → b.v807956 f = d.v807956 f → d = b := fun d x y z =>
    (only d (ν.on d x) z).resolve_right fun e => w011662 (e ▸ y)
  have : 2 < A.card := Finset.two_lt_card.2 ⟨b, w427540, c, (w636913 _).2 ⟨a, p⟩, c', (w636913 _).2 ⟨a', p'⟩,
    fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
    fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
  omega

theorem v791575 (h : w550261) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : w984841 W f Q) (T : ν.w021741) (i : Fin m)
    (c : w590459 W f) (e : ∀ P, w889499 ν i P → c.D P = 0) {z : L} (hz : z ∈ w169090 c.D) (hV : z ∈ (ν.w538610 i).1.V)
    (v : (ν.w538610 i).2.1 ((ν.w538610 i).1.v040221 z) = exp (c.E (ν.w538610 i).1 (ν.w538610 i).2)) : w883243 (w989473 ν i) z := by
  obtain ⟨-, -, w042049, -, w682313⟩ := h.w223723 K L W hW f m Q ν T i
  obtain ⟨-, -, -, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, le, inv, -⟩ := h.w868155 K L W hW f ν.tr _ (hb (ν.w538610 i)).1
  have u := c.unit _ (ν.w256846 i)
  have t0 : c.t (w989473 ν i) ≠ 0 := fun q => by simp [q] at u
  have a : (c.t (w989473 ν i))⁻¹ ∈ w989473 ν i := (w042049 _).2 ⟨(ValuationSubring.valuation_le_one_iff _ _).1 (by simp [u]),
    fun P q => by rw [map_inv₀, P.w719894 t0, ← q, ← c.w630204, e P q]; simp⟩
  have a' := (w682313 _ a).2.2.1
  rw [(ν.w538610 i).1.w675989 u, map_inv₀, (ν.w538610 i).2.w719894 ((ν.w538610 i).1.w341591.2 u), ← c.closed _ (ν.w256846 i),
    ← v] at a'
  have m : z ∈ w989473 ν i := (w042049 _).2 ⟨hV, fun P q => by simpa [e P q] using w459524.1 hz P⟩
  refine ⟨fun q => by simpa [q, v005280.w156057] using v.symm, m, inv _ m
    (((ValuationSubring.valuation_le_one_iff _ _).2 (le m)).antisymm (not_lt.1 fun s => ?_))⟩
  exact (((hb _).2 _).2.2.1 s).2.not_ge ((inv_le_one₀ (by simp [v, pos_iff_ne_zero])).1 a')

end w283264
open w283264

theorem w452301 (h : w550261) : w692647.w042895 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T i st w641148 d C hd hC
  obtain ⟨-, p2, -, w182631, -⟩ := h.w223723 K L W hW f m Q ν T i
  obtain ⟨-, ⟨c₁, D₁, E₁⟩, -⟩ := h.w961102 K L W hW f m Q ν T d C hd hC
  obtain ⟨⟨c₂, D₂, E₂, E₂'⟩, -⟩ := (h.w069986 K L W hW f m Q ν).2 _ (ν.w256846 i) (ν.off i) (Q i) (ν.centre i).symm
  have add := (h.sections K L W hW f ν.tr).2.2
  obtain ⟨c₃, -, D₃, E₃⟩ := add c₁ c₂ (-1)
  obtain ⟨c, -, D, E⟩ := add c₃ c₃ 15
  have deg : ∀ V ∈ w037300 W f, (c.E V).degree = 16 * (2 * V.g - 2 + ν.w156835 V - (c₂.E V).degree) := fun V a => by
    simp only [E, E₃, map_add, map_zsmul, E₁ V a, smul_eq_mul]; ring
  have val : ∀ P, c.D P = (16 • (C + ∑ j, v749107 (Q j) - v749107 (Q i)) : w385141 K L) P + 16 * P.v121985 (d f) := fun P => by
    simp only [D, D₃, D₁, D₂, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, w042603, smul_eq_mul,
      nsmul_eq_mul]
    push_cast; ring
  obtain ⟨z, hz, r, v⟩ := h.w268431 K L W hW f m Q ν c _ (ν.w256846 i) (ν.off i) (fun V a q => by
    have := st V a
    have := w714217 ν V
    rw [deg V a, E₂' V q, map_zero]; omega) (by
    have := st _ (ν.w256846 i)
    have lt := w761152 ν i
    rw [deg _ (ν.w256846 i), E₂, Finsupp.degree_single]
    by_cases q : 2 * (ν.w538610 i).1.g - 2 + ν.w156835 (ν.w538610 i).1 ≤ 1
    · obtain ⟨g, s⟩ := v532100 h hW ν w641148 (ν.w256846 i) q lt
      exact .inr ⟨g, by omega, s⟩
    · exact .inl (by omega))
  have d0 := w823926 hd ν.tr
  refine ⟨z * d f ^ 16, w459524.2 fun P => ?_, ?_⟩
  · rw [map_mul, map_pow, P.w719894 d0, ← exp_nsmul, eq_sub_of_add_eq (val P).symm, sub_eq_add_neg, exp_add]
    exact mul_le_mul' (w459524.1 hz P) (by simp)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ d0)]
  refine ⟨r, v791575 h hW ν T i c (fun P q => ?_) hz (r _ (ν.w256846 i)) v⟩
  have o : P.v121985 (d f) = -C P := by
    have := (w985506 hd P (w182631 P q).1).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [hC P, neg_neg, v921748.v121985, this, v921748.v121985]
  have s : (∑ j, v749107 (Q j) : w385141 K L) P = v749107 (Q i) P := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_single i (fun j _ n => Finsupp.single_eq_of_ne' fun e => n (ν.inj ?_)) (by simp)
    exact p2 _ (ν.w256846 j) ((ν.centre j).trans (e ▸ q))
  rw [val, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, s, o]
  simp

end w439130.v240138.w692647
