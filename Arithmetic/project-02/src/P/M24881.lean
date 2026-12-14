import P.M17723

noncomputable section
namespace w439130.v240138
open w563048.V Module IsLocalRing w961285 Filter
open scoped Classical

namespace w066482
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
  {W : ValuationSubring K} {f : L} {m : ℕ} {Q₀ : Fin m → v921748 K L}

theorem v379560 (h : w374527) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : w984841 W f Q₀) (y : ∀ V : v005280 L W, V.v760515)
    (h1 : ∀ b : v782116 L W, b.1 ∈ w037300 W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1)
    (h2 : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.v807956 f = b'.v807956 f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) :
    ∃ x ∈ w163803 W.toSubring f, ∀ V ∈ w037300 W f, V.v040221 x = y V := by
  obtain ⟨w674330, w399631, hV, hb, -⟩ := h.basic K L W hW
  have w514551 : ∀ V : v005280 L W, w523590 (ResidueField W) V.v760515 := fun V => (hV V).1
  obtain ⟨hfin, -, -, w633870, w485342, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨-, ⟨c₀, t₀, D₀, E₀⟩, w081924⟩ := h.sections K L W hW f ν.tr
  have ring : ∀ b : v782116 L W, b.1 ∈ w037300 W f → b.2.1 (b.1.v040221 f) ≤ 1 → f ∈ b.ring := fun b on e =>
    ((hb b).2 f).2.1.2 ⟨on.1, e⟩
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    (v906964 (φ := V.v040221 f) (y := y V) fun P e => h1 ⟨V, P⟩ on (ring ⟨V, P⟩ on e)).and
      (w454098 (((hV V).2.2.1 f).1 on) (2 * V.g - 1 + ν.v259673 V))).exists
  obtain ⟨c, w130284, w930378, w879939⟩ := w081924 c₀ c₀ n
  have pole : ∀ b : v782116 L W, b.1 ∈ w037300 W f → f ∉ b.v807956 f →
      b.2.ev (y b.1 / b.1.v040221 (c.t (b.v807956 f))) = 0 := fun b on e => by
    have := w023164 fun s => e (w136735 (.inl rfl) (ring b on s) (w551681 rfl))
    refine b.2.w362701 ?_
    rw [map_zero, sub_zero]
    refine w863345 (b.1.w341591.2 (c.unit b on)) ?_ (w459524.1 (hn _ on).1 b.2)
    rw [← c.closed b on, w879939, E₀ _ on, Finsupp.add_apply]
    omega
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => by rw [w879939, E₀ _ on]; exact (hn V on).2) y ⟨fun V on => by
      rw [w879939, E₀ _ on]
      exact w916034 (le_add_of_nonneg_left (negPart_nonneg _)) (hn V on).1, fun b b' on w937026 e => by
      by_cases s : f ∈ b.v807956 f
      · by_cases ne : b = b'
        · rw [ne]
        have t1 : c.t (b.v807956 f) = 1 := by rw [w130284, t₀, ite_eq_left s, one_zpow, mul_one]
        rw [← e, t1, v005280.w668737, v005280.w668737, div_one, div_one]
        exact h2 b (huniq b b' on w937026 e ne).1 b' (huniq b' b w937026 on e.symm (Ne.symm ne)).1
          ((h.w868155 K L W hW f ν.tr _ (hb b).1).2.2.1 s) e
      · rw [pole b on s, pole b' w937026 (e ▸ s)]⟩
  refine ⟨x, (w485342 x).2 ⟨(w633870 x).2 fun Q e => ?_, fun V on => (hx' V on).1⟩, fun V on => (hx' V on).2⟩
  simpa [w930378, D₀, w630801 e] using w459524.1 hx Q

theorem v979759 (h : w374527) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : w984841 W f Q₀) (b : v782116 L W)
    (on : b.1 ∈ w037300 W f) (off : b ∉ ν.N) (Q : v921748 K L) (hQ : v807956 W f (w404988 W Q) = b.v807956 f) (u : L)
    (hu : u ∈ b.v807956 f) (o : b.2.v121985 (b.1.v040221 u) = 1) (z : Q.1 u < 1) :
    (∃ c : w590459 W f, c.D = v749107 Q ∧ c.E b.1 = v749107 b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧ Q.v121985 u = 1 ∧
      ∀ Q' : v921748 K L, v807956 W f (w404988 W Q') = b.v807956 f → Q'.1 u < 1 → Q' = Q := by
  obtain ⟨w674330, w399631, hV, hb, hs⟩ := h.basic K L W hW
  have w514551 : ∀ V : v005280 L W, w523590 (ResidueField W) V.v760515 := fun V => (hV V).1
  obtain ⟨-, huniq, w795580, -⟩ := h.exact K L W hW f m Q₀ ν
  have only : ∀ b' : v782116 L W, b'.1 ∈ w037300 W f → b'.v807956 f = b.v807956 f → b' = b := fun b' w937026 e =>
    by_contra fun ne => off (huniq b b' on w937026 e.symm (Ne.symm ne)).1
  have w575353 : b.1.v040221 u ≠ 0 := fun e => by simp [e, v921748.v121985] at o
  have v1 := b.1.w341591.1 w575353
  have u0 : u ≠ 0 := fun e => w575353 (e ▸ b.1.w156057)
  let c : w590459 W f :=
    { t := fun O => if O = b.v807956 f then u⁻¹ else 1
      D := (w269440 K u).filter fun Q' => v807956 W f (w404988 W Q') = b.v807956 f
      E := Pi.single b.1 (v749107 b.2)
      unit := fun b' w937026 => by
        split_ifs with e
        · rw [only b' w937026 e, map_inv₀, v1, inv_one]
        · exact map_one _
      w630204 := fun Q' => by
        rw [Finsupp.filter_apply, w042603]
        split_ifs <;> simp [v921748.v121985]
      closed := fun b' w937026 => by
        split_ifs with e
        · rw [only b' w937026 e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.w675989 v1, ← o]
          simp [v921748.v121985]
        · rw [v005280.w668737, show b'.2.v121985 1 = 0 by simp [v921748.v121985], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have w930378 : ∀ Q', c.D Q' = if v807956 W f (w404988 W Q') = b.v807956 f then Q'.v121985 u else 0 := fun Q' => by
    rw [← w042603]; rfl
  have c1 : c.E b.1 = v749107 b.2 := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = 1 := by
    rw [w795580 c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have key : ∀ Q' : v921748 K L, v807956 W f (w404988 W Q') = b.v807956 f → Q'.1 u < 1 → v749107 Q' = c.D := fun Q' e z' =>
    w819055 (fun R => by
      rw [w930378, Finsupp.single_apply]
      split_ifs with e1 e2 e2
      · exact e1 ▸ (Q'.v456744 u0).2 z'
      · exact (e2 (e1 ▸ e)).elim
      · exact (R.w866371 u).2 (((hs R).2 u).2.1.1
          ((h.w868155 K L W hW f ν.tr _ (hs R).1).2.2.1 (e2 ▸ hu))).1
      · rfl) (by rw [deg, Finsupp.degree_single])
  refine ⟨⟨c, (key Q hQ z).symm, c1, c0⟩, ?_, fun Q' e z' => ?_⟩
  · have := w930378 Q
    rwa [← key Q hQ z, Finsupp.single_eq_same, ite_eq_left hQ, eq_comm] at this
  · exact Finsupp.single_left_injective one_ne_zero ((key Q' e z').trans (key Q hQ z).symm)

theorem v901826 (h : w374527) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : w984841 W f Q₀) (b : v782116 L W)
    (on : b.1 ∈ w037300 W f) (off : b ∉ ν.N) (Q : v921748 K L) (hQ : v807956 W f (w404988 W Q) = b.v807956 f) :
    ∃ u ∈ b.v807956 f, b.2.v121985 (b.1.v040221 u) = 1 ∧ Q.1 u < 1 := by
  obtain ⟨w674330, w399631, hV, hb, hs⟩ := h.basic K L W hW
  have w514551 : ∀ V : v005280 L W, w523590 (ResidueField W) V.v760515 := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨w114966, ⟨c₀, -, -, E₀⟩, w081924⟩ := h.sections K L W hW f ν.tr
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    w454098 (((hV V).2.2.1 f).1 on) (2 * V.g + 1 + ν.v259673 V)).exists
  obtain ⟨c, -, -, w879939⟩ := w081924 c₀ c₀ n
  have hd : ∀ V ∈ w037300 W f, 2 * V.g + 1 + ν.v259673 V ≤ (c.E V).degree := fun V on => by
    rw [w879939, E₀ _ on]; exact hn V on
  obtain ⟨y, hy, w223984, w253539⟩ := w601290 h.w515110 (c.E b.1) (v288850 ν.N b.1) (P := b.2) (mt w324934.1 off)
    (le_trans (add_le_add_right (w597778 ν b.1) _) (hd _ on))
  have zero : ∀ b' ∈ ν.N, b'.2.ev ((Pi.single b.1 y : ∀ V : v005280 L W, V.v760515) b'.1 / b'.1.v040221 (c.t (b'.v807956 f))) = 0 := by
    obtain ⟨V, P⟩ := b
    rintro ⟨V', P'⟩ hN
    by_cases s : V' = V
    · subst s
      rw [Pi.single_eq_same]
      refine P'.w362701 ?_
      rw [map_zero, sub_zero]
      refine w863345 (V'.w341591.2 (c.unit ⟨V', P'⟩ on)) ?_ (w253539 P' (w324934.2 hN))
      exact (sub_one_lt _).trans_eq (c.closed ⟨V', P'⟩ on)
    · rw [Pi.single_eq_of_ne s]
      exact P'.w362701 (by simp)
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => le_trans (by omega) (hd V on)) (Pi.single b.1 y) ⟨fun V _ => by
      by_cases s : V = b.1
      · subst s
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne s]
        exact zero_mem _, fun b₁ b₂ w123209 w442274 e => by
      by_cases ne : b₁ = b₂
      · rw [ne]
      · rw [zero _ (huniq _ _ w123209 w442274 e ne).1, zero _ (huniq _ _ w442274 w123209 e.symm (Ne.symm ne)).1]⟩
  have mem : x / c.t (b.v807956 f) ∈ b.v807956 f :=
    ((w114966 c).2 x hx fun V on => (hx' V on).1).1 _ (hb b).1 ((hb b).2 f).1
  generalize hu : x / c.t (b.v807956 f) = u at mem
  have o : b.2.1 (b.1.v040221 u) = WithZero.exp (-1) := by
    rw [← hu, b.1.w902229 (hx' _ on).1 (c.unit b on), (hx' _ on).2, Pi.single_eq_same, map_div₀, w223984,
      b.2.w719894 (b.1.w341591.2 (c.unit b on)), ← c.closed b on, ← WithZero.exp_sub, sub_sub_cancel_left]
  have lw := h.w868155 K L W hW f ν.tr _ (hb b).1
  have w371077 : u ∈ b.1.V := (((hb b).2 u).2.1.1 (lw.2.2.1 mem)).1
  obtain ⟨w087246, w105579⟩ := ((hs Q).2 u).2.2.1 (((lw.2.2.2.2.2.2.2.1 _ (hs Q).1).1 hQ.symm u mem).2
    (((hb b).2 u).2.2.2 ⟨w371077, w094055.v277543.2 o.le⟩))
  have w841399 : Q.ev u ∈ W := (W.valuation_le_one_iff _).1 w105579.le
  refine ⟨u - algebraMap K L (Q.ev u), sub_mem mem (w428249 w841399), ?_, Q.w350113 w087246⟩
  rw [b.1.w286203 w371077 ((b.1.above _).2 w841399), b.1.w369072 ⟨_, w841399⟩,
    (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 w105579), map_zero, sub_zero, w345134 o, neg_neg]

end w066482

theorem w988693 (h : w374527) : w446596 := by
  intro K L _ _ _ _ _ _ W hW f m Q₀ ν
  refine ⟨w066482.v379560 h hW ν, fun b on off Q hQ =>
    ⟨?_, fun u hu o z => (w066482.v979759 h hW ν b on off Q hQ u hu o z).2⟩⟩
  obtain ⟨u, hu, o, z⟩ := w066482.v901826 h hW ν b on off Q hQ
  exact (w066482.v979759 h hW ν b on off Q hQ u hu o z).1

end w439130.v240138
