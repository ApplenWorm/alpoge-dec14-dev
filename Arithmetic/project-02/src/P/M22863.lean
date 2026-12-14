import P.M84505

namespace w439130.v240138.w692647
open w563048.V IsLocalRing WithZero
open scoped Classical
namespace w769033

section
variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [w523590 k F]

theorem w548009 (h : w090445) (D : w385141 k F) (A : Finset (v921748 k F)) (τ : v921748 k F → F) (w : v921748 k F → k)
    (hτ : ∀ P, P.1 (τ P) = exp (D P)) (d : 2 * (w236986 k F : ℤ) - 1 + A.card ≤ D.degree) :
    ∃ y ∈ w169090 D, ∀ P ∈ A, P.1 (y / τ P - algebraMap k F (w P)) < 1 := by
  obtain ⟨y, hy, e⟩ := (h k F).2 D (D - ∑ Q ∈ A, v749107 Q) (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
    (by simp; omega) (fun P => algebraMap k F (w P) * τ P) fun P => by
      rw [map_mul, hτ]; exact mul_le_of_le_one_left' (w425345 P _)
  refine ⟨y, hy, fun P a => ?_⟩
  have t0 : τ P ≠ 0 := fun z => by simpa [z] using (hτ P).symm
  have e : P.1 (algebraMap k F (w P) * τ P - y) ≤ exp ((D - ∑ Q ∈ A, v749107 Q) P) := e P
  have q : (D - ∑ Q ∈ A, v749107 Q : w385141 k F) P = D P - 1 := by simp [Finsupp.single_apply, a]
  rw [div_sub' t0, map_div₀, Valuation.map_sub_swap, mul_comm, hτ, div_lt_one₀ (by simp [pos_iff_ne_zero])]
  exact e.trans_lt (by rw [q, exp_lt_exp]; omega)

theorem v968951 (h : w090445) {D : w385141 k F} (g : (w236986 k F : ℤ) = 0) (d : D.degree = 0) :
    ∃ y : F, y ≠ 0 ∧ D + w269440 k y = 0 := by
  have e := (h k F).1 D (by omega)
  obtain ⟨y, hy, w253539⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := w169090 D) fun z => by
    rw [v750528, z, finrank_bot] at e
    omega
  refine ⟨y, w253539, ?_⟩
  have p := (w756711 w253539).1 hy
  have q : (w269440 k y + D).degree = 0 := by rw [map_add, w559978, d, add_zero]
  rw [add_comm]
  ext P
  by_contra c
  exact c ((Finset.sum_eq_zero_iff_of_nonneg fun R _ => p R).1 q P (Finsupp.mem_support_iff.2 c))

omit [CharZero k] in
theorem w491780 {D : w385141 k F} {x s : F} (s0 : s ≠ 0) (hx : x ∈ w169090 (D + w269440 k s)) : x * s ∈ w169090 D := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · rw [w756711 (mul_ne_zero x0 s0), w837436 x0 s0, add_assoc, add_comm _ D]
    exact (w756711 x0).1 hx

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → v921748 K L}

theorem w297597 (c : w590459 W f) (b : v782116 L W) (a : b.1 ∈ w037300 W f) :
    b.2.1 (b.1.v040221 (c.t (b.v807956 f))) = exp (c.E b.1 b.2) := by
  rw [c.closed b a]; exact b.2.w719894 (b.1.w341591.2 (c.unit b a))

variable [IsAlgClosed K] [CharZero K] [w523590 K L]

theorem w620169 (h : w865599) (hW : ∀ q : ℚ, (q : K) ∈ W) (c : w590459 W f) (N : Finset (v782116 L W))
    (w : Subring L → ResidueField W) {V : v005280 L W} (hV : V ∈ w037300 W f)
    (d : 2 * V.g - 1 + (N.filter fun b => b.1 = V).card ≤ (c.E V).degree) : ∃ y ∈ w169090 (c.E V), ∀ p, ⟨V, p⟩ ∈ N →
      p.1 (y / V.v040221 (c.t (v782116.v807956 ⟨V, p⟩ f)) - algebraMap _ _ (w (v782116.v807956 ⟨V, p⟩ f))) < 1 := by
  obtain ⟨_, _, w573381, -⟩ := h.basic K L W hW
  have := (w573381 V).1
  have inj : Function.Injective fun p : v921748 (ResidueField W) V.v760515 => (⟨V, p⟩ : v782116 L W) :=
    fun p q e => by cases e; rfl
  have le : (N.preimage _ inj.injOn).card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn _ (fun p a => Finset.mem_filter.2 ⟨Finset.mem_preimage.1 a, rfl⟩) inj.injOn
  obtain ⟨y, hy, e⟩ := w548009 h.w515110 (c.E V) (N.preimage _ inj.injOn) (fun p => V.v040221 (c.t (v782116.v807956 ⟨V, p⟩ f)))
    (fun p => w (v782116.v807956 ⟨V, p⟩ f)) (fun p => w297597 c ⟨V, p⟩ hV) (by unfold v005280.g at d; omega)
  exact ⟨y, hy, fun p a => e p (Finset.mem_preimage.2 a)⟩

theorem w500734 (h : w865599) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : w984841 W f Q) (c : w590459 W f)
    (w : Subring L → ResidueField W) {y : ∀ V : v005280 L W, V.v760515} (hy : ∀ V ∈ w037300 W f, y V ∈ w169090 (c.E V))
    (e : ∀ b ∈ ν.N, b.2.ev (y b.1 / b.1.v040221 (c.t (b.v807956 f))) = w (b.v807956 f)) : c.w650763 y :=
  ⟨hy, fun b b' a a' l => by
    by_cases q : b = b'
    · subst q; rfl
    · have two := (h.exact K L W hW f m Q ν).2.1
      rw [e b (two b b' a a' l q).1, e b' (two b' b a' a l.symm (Ne.symm q)).1, l]⟩

theorem w865349 (h : w865599) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : w984841 W f Q) (c : w590459 W f) {b : v782116 L W}
    (hb : b.1 ∈ w037300 W f) (d : ∀ V ∈ w037300 W f, V ≠ b.1 → 2 * V.g - 1 + ν.v259673 V ≤ (c.E V).degree)
    (d' : 2 * b.1.g + ν.v259673 b.1 ≤ (c.E b.1).degree) :
    ∃ z ∈ w169090 c.D, (∀ V ∈ w037300 W f, z ∈ V.V) ∧ b.2.1 (b.1.v040221 z) = exp (c.E b.1 b.2) := by
  choose! y hy e using fun V (hV : V ∈ w037300 W f) => w620169 h hW c (insert b ν.N) 1 hV (by
    rw [Finset.filter_insert]
    split_ifs with q
    · subst q
      have := Finset.card_insert_le b (ν.N.filter fun a => a.1 = b.1)
      unfold w984841.v259673 at d'
      omega
    · exact d V hV (Ne.symm q))
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V a _ => by
    by_cases q : V = b.1
    · subst q; omega
    · exact d V a q) y (w500734 h hW ν c 1 hy fun a n => a.2.w362701 (e a.1 (ν.on a n) a.2 (Finset.mem_insert_of_mem n)))
  refine ⟨x, hx, fun V a => (r V a).1, ?_⟩
  have := b.2.1.map_one_add_of_lt (e b.1 hb b.2 (Finset.mem_insert_self _ _))
  rw [Pi.one_apply, map_one, add_sub_cancel, map_div₀, w297597 c b hb, div_eq_one_iff_eq (by simp)] at this
  rw [(r _ hb).2, this]

theorem trivial (h : w865599) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : w984841 W f Q) (c : w590459 W f) {V₀ : v005280 L W}
    (h₀ : V₀ ∈ w037300 W f) (d : ∀ V ∈ w037300 W f, V ≠ V₀ → 2 * V.g - 1 + ν.v259673 V ≤ (c.E V).degree) (g : V₀.g = 0)
    (e₀ : c.E V₀ = 0) (self : ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.v807956 f = a'.v807956 f → a = a') :
    ∃ z ∈ w169090 c.D, (∀ V ∈ w037300 W f, z ∈ V.V) ∧ V₀.v040221 z = 1 := by
  have : ∀ O : Subring L, ∃ w : ResidueField W, ∀ a ∈ ν.N, a.1 = V₀ → a.v807956 f = O →
      a.2.ev (1 / a.1.v040221 (c.t (a.v807956 f))) = w := fun O => by
    by_cases q : ∃ a ∈ ν.N, a.1 = V₀ ∧ a.v807956 f = O
    · obtain ⟨a, n, p, rfl⟩ := q
      exact ⟨_, fun a' n' p' l => by rw [self a' n' a n p' p l]⟩
    · exact ⟨0, fun a n p l => (q ⟨a, n, p, l⟩).elim⟩
  choose w hw using this
  choose! y hy e using fun V (hV : V ∈ w037300 W f) (q : V ≠ V₀) => w620169 h hW c ν.N w hV (d V hV q)
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c {V₀} (by simp [g, e₀]) self d (fun V => if V = V₀ then 1 else y V)
    (w500734 h hW ν c w (fun V a => by
      split_ifs with q
      · subst q
        exact e₀ ▸ w459524.2 fun _ => by simp
      · exact hy V a q) fun a n => by
      split_ifs with q
      · exact hw _ a n q rfl
      · exact a.2.w362701 (e a.1 (ν.on a n) q a.2 n))
  exact ⟨x, hx, fun V a => (r V a).1, by rw [(r _ h₀).2, ite_eq_left rfl]⟩

theorem v224228 (h : w865599) (hW : ∀ q : ℚ, (q : K) ∈ W) (tr : Transcendental K f) (c : w590459 W f) {s : L}
    (u : ∀ V ∈ w037300 W f, V.V.valuation s = 1) :
    ∃ c' : w590459 W f, c'.D = c.D + w269440 K s ∧ ∀ V, c'.E V = c.E V + w269440 _ (V.v040221 s) := by
  obtain ⟨_, _, w573381, -⟩ := h.basic K L W hW
  obtain ⟨c', -, w121947, w038366⟩ := (h.sections K L W hW f tr).2.2 c ⟨fun _ => s, -w269440 K s, fun V => -w269440 _ (V.v040221 s),
    fun a n => u _ n, fun R => by rw [Finsupp.neg_apply, w042603], fun a n => by
      have := (w573381 a.1).1
      rw [Finsupp.neg_apply, w042603]⟩ (-1)
  exact ⟨c', by rw [w121947, neg_one_zsmul, neg_neg], fun V => by rw [w038366, neg_one_zsmul, neg_neg]⟩

end w769033
open w769033

theorem w657947 (h : w865599) : w692647.v810589 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c b hb _ d d'
  obtain d' | ⟨g, d', self⟩ := d'
  · exact w865349 h hW ν c hb d d'
  obtain ⟨_, _, w573381, -⟩ := h.basic K L W hW
  have : ∀ V : v005280 L W, ∃ y : V.v760515, y ≠ 0 ∧ (V = b.1 → c.E V + w269440 _ y = 0) := fun V => by
    by_cases q : V = b.1
    · subst q
      have := (w573381 b.1).1
      exact (v968951 h.w515110 g d').imp fun y a => ⟨a.1, fun _ => a.2⟩
    · exact ⟨1, one_ne_zero, fun e => (q e).elim⟩
  choose y w253539 hy using this
  obtain ⟨s, hs⟩ := (h.closure K L W hW f ν.tr).2.2.2.2.2.2.2.2 y
  have u : ∀ V ∈ w037300 W f, V.V.valuation s = 1 := fun V a => V.w341591.1 ((hs V a).2.trans_ne (w253539 V))
  have s0 : s ≠ 0 := fun z => by simpa [z] using u _ hb
  obtain ⟨c', w121947, w038366⟩ := v224228 h hW ν.tr c u
  obtain ⟨x, hx, r, r'⟩ := w769033.trivial h hW ν c' hb (fun V a q => by
    have := (w573381 V).1
    rw [w038366, map_add, w559978, add_zero]; exact d V a q) g (by rw [w038366, (hs _ hb).2, hy _ rfl]) self
  have hz : x * s ∈ w169090 c.D := w769033.w491780 s0 (w916034 w121947.le hx)
  have r₁ : ∀ V ∈ w037300 W f, x * s ∈ V.V := fun V a => V.V.mul_mem x s (r V a) (hs V a).1
  refine ⟨x * s, hz, r₁, ?_⟩
  have := (w573381 b.1).1
  rw [b.1.w574632 (r _ hb) (hs _ hb).1, r', one_mul, (hs _ hb).2, b.2.w719894 (w253539 _),
    eq_neg_of_add_eq_zero_left (hy _ rfl), Finsupp.neg_apply, w042603]

end w439130.v240138.w692647
