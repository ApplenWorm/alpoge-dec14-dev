import P.M33722

noncomputable section
namespace w439130.v240138.w235297
open w563048.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
  {W : ValuationSubring K} [H : v479324 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : v782116 L W} {V : v005280 L W}
  {m : ℕ} {Q : Fin m → v921748 K L} (ν : w984841 W f Q)

theorem w861821 {k F : Type} [Field k] [Field F] [Algebra k F] {P : v921748 k F} {u : F} (h : P.v121985 u = 1) :
    u ≠ 0 ∧ P.1 u = WithZero.exp (-1) ∧ P.1 u < 1 := by
  have u0 : u ≠ 0 := by rintro rfl; simp [v921748.v121985] at h
  exact ⟨u0, by rw [P.w719894 u0, h], (P.v456744 u0).1 (by omega)⟩

theorem w664590 {k F : Type} [Field k] [Field F] [Algebra k F] {P : v921748 k F} {u x : F} (h : P.v121985 u = 1)
    (hx : P.1 x < 1) : P.1 (x / u) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  have := (P.v456744 x0).2 hx
  rw [map_div₀, P.w719894 x0, (w861821 h).2.1, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem w177018 (hx : x ∈ b.1.V) {a a' : W} (h : b.2.1 (b.1.v040221 (x - algebraMap K L a)) < 1)
    (h' : b.2.1 (b.1.v040221 (x - algebraMap K L a')) < 1) :
    b.1.v040221 (x - algebraMap K L a) = b.1.v040221 (x - algebraMap K L a') := by
  rw [w801061 hx] at h h' ⊢
  rw [w801061 hx, w820652 _ h h']

theorem w063693 (hb : b.1 ∈ w037300 W f) (hb' : b'.1 ∈ w037300 W f) (e : b.v807956 f = b'.v807956 f) (ne : b ≠ b') :
    b ∈ ν.N ∧ ∀ b'' : v782116 L W, b''.1 ∈ w037300 W f → b.v807956 f = b''.v807956 f → b'' = b ∨ b'' = b' :=
  (H.h.exact K L W H.rat f m Q ν).2.1 b b' hb hb' e ne

variable (f b z) in
structure v209447 (a : W) : Prop where
  on : b.1 ∈ w037300 W f
  mem : z ∈ w163803 W.toSubring f
  lt : b.ring.valuation (f - algebraMap K L a) < 1
  one : b.2.v121985 (b.1.v040221 z) = 1
  two : ∀ b' : v782116 L W, b'.1 ∈ w037300 W f → b' ≠ b → b.v807956 f = b'.v807956 f →
    b'.2.1 (b'.1.v040221 z) < b'.2.1 (b'.1.v040221 (f - algebraMap K L a)) ∧
      b'.2.v121985 (b'.1.v040221 (f - algebraMap K L a)) = 1 ∧ b.2.v121985 (b.1.v040221 (f - algebraMap K L a)) = 1
  unit : ∀ b' : v782116 L W, b'.1 ∈ w037300 W f → b'.ring.valuation (f - algebraMap K L a) < 1 → b.v807956 f ≠ b'.v807956 f →
    b'.2.1 (b'.1.v040221 z - 1) < b'.2.1 (b'.1.v040221 (f - algebraMap K L a))

theorem w638511 (hb : b.1 ∈ w037300 W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.v807956 f = b.v807956 f → ∃ a ∈ W, b'.2.v121985 (b'.1.v040221 (f - algebraMap K L a)) = 1) :
    ∃ z a, v209447 f z b a := by
  obtain ⟨a, ha⟩ := w065115 hr
  have lt (b' : v782116 L W) (e : b.v807956 f = b'.v807956 f) := w564741 ν.tr (w324472 b) (w324472 b') e
    (w041859 ν.tr (w324472 b) hr (w832197 a)) ha
  have hN' (b') (h : b' ∈ ν.N) (e : b.v807956 f = b'.v807956 f) : b'.2.v121985 (b'.1.v040221 (f - algebraMap K L a)) = 1 := by
    obtain ⟨a', m', h'⟩ := hN b' h e.symm
    rwa [w177018 (ν.on b' h).1 (a' := ⟨a', m'⟩) (w284075.1 (lt b' e)).2 (w861821 h').2.2]
  obtain ⟨z, hz, h⟩ := w324956 ν (w208114 ν.tr a)
    (fun b' => if b.v807956 f = b'.v807956 f then if b' = b then b'.2.u else 0 else 1)
    (fun b' => if b' = b then b'.2.1 b'.2.u else b'.2.1 (b'.1.v040221 (f - algebraMap K L a))) (fun b' h1 _ => by
      constructor
      · split_ifs <;> simp [(w866409 _).le]
      · split_ifs <;> simp [w802482, w114687 h1]) fun b₁ _ b₂ _ _ e => by
      have z (b' : v782116 L W) : b'.2.ev (if b' = b then b'.2.u else 0) = 0 := b'.2.w362701 (by
        split_ifs <;> simp [w866409])
      have o (b' : v782116 L W) : b'.2.ev 1 = 1 := b'.2.w362701 (by simp)
      rw [← e]
      by_cases c : b.v807956 f = b₁.v807956 f
      · rw [if_pos c, if_pos c, z, z]
      · rw [if_neg c, if_neg c, o, o]
  refine ⟨z, a, hb, hz, ha, ?_, fun b' h1 ne e => ⟨?_, hN' b' (w063693 ν h1 hb e.symm ne).1 e,
    hN' b (w063693 ν hb h1 e ne.symm).1 rfl⟩, fun b' h1 h2 ne => ?_⟩
  · have := h b ⟨hb, ha⟩ hb hr
    simp only [if_true] at this
    rw [v921748.v121985, b.2.1.map_eq_of_sub_lt this]
    exact b.2.w622521.2.1
  · simpa [ne, e] using h b' ⟨h1, lt b' e⟩ h1 (w602033 (lt b' e))
  · have : b' ≠ b := fun c => ne (c ▸ rfl)
    simpa [ne, this] using h b' ⟨h1, h2⟩ h1 (w602033 h2)

variable {a : W} (c : v209447 f z b a)
include c

theorem v209447.v099498 : f ∈ b.ring := w602033 c.lt

theorem v209447.w457074 : b.ring.valuation z < 1 := w284075.2 ⟨by
  by_contra h; exact (w861821 c.one).1 (b.1.w280653 h), (w861821 c.one).2.2⟩

theorem v209447.unit' (h1 : b'.1 ∈ w037300 W f) (h2 : b'.ring.valuation (f - algebraMap K L a) < 1)
    (ne : b.v807956 f ≠ b'.v807956 f) : b'.2.1 (b'.1.v040221 z) = 1 := by
  simpa using b'.2.1.map_eq_of_sub_lt (x := 1) (by simpa using (c.unit b' h1 h2 ne).trans (w284075.1 h2).2)

include ν

theorem v209447.flat (hx : x ∈ w163803 W.toSubring f) : ∃ (c₀ c₁ : W) (x' : L),
    x = algebraMap K L c₀ + (f - algebraMap K L a) * algebraMap K L c₁ + x' ∧ b.ring.valuation x' < 1 ∧
      ∀ b' : v782116 L W, b'.1 ∈ w037300 W f → b' ≠ b → b.v807956 f = b'.v807956 f →
        b'.2.1 (b'.1.v040221 x') < b'.2.1 (b'.1.v040221 (f - algebraMap K L a)) := by
  have hl := w041859 ν.tr (w324472 b) c.v099498
  obtain ⟨c₀, h₀⟩ := w065115 (w033326 ν.tr (w324472 b) (hl hx))
  have m₀ := sub_mem hx (w264471 (R := W.toSubring) c₀.2)
  by_cases h : ∃ b' : v782116 L W, b'.1 ∈ w037300 W f ∧ b' ≠ b ∧ b.v807956 f = b'.v807956 f
  · obtain ⟨b', h1, ne, e⟩ := h
    have o := (c.two b' h1 ne e).2.1
    have l := w284075.1 (w564741 ν.tr (w324472 b) (w324472 b') e (hl m₀) h₀)
    have mt := w046100 ν.tr h1 (w832197 a)
    obtain ⟨c₁, e₁⟩ := residue_surjective
      (b'.2.ev (b'.1.v040221 (x - algebraMap K L c₀) / b'.1.v040221 (f - algebraMap K L a)))
    have m₁ := (b'.1.above _).2 c₁.2
    refine ⟨c₀, c₁, x - algebraMap K L c₀ - (f - algebraMap K L a) * algebraMap K L c₁, by ring, ?_,
      fun b'' h2 ne' e' => ?_⟩
    · refine b.ring.valuation.map_sub_lt h₀ ?_
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le c.lt (v171196.2 ((w324472 b _).2 c₁.2))
    · obtain rfl := ((w063693 ν c.on h1 e ne.symm).2 b'' h2 e').resolve_left ne'
      have := b''.2.w350113 (w664590 o l.2)
      rw [← e₁, div_sub' (w861821 o).1, map_div₀, div_lt_one₀ (by simpa [zero_lt_iff] using (w861821 o).1)] at this
      rwa [b''.1.w286203 l.1 (mul_mem mt m₁), b''.1.w574632 mt m₁, b''.1.w369072]
  · exact ⟨c₀, 0, _, by simp, h₀, fun b' h1 h2 h3 => (h ⟨b', h1, h2, h3⟩).elim⟩

theorem v209447.split (hx : x ∈ w163803 W.toSubring f) : ∃ c₀ μ : W, W.valuation (μ : K) < 1 ∧ ∃ u ∈ w163803 W.toSubring f,
    ∃ v ∈ w163803 W.toSubring f, ∃ r ∈ w163803 W.toSubring f,
      x = algebraMap K L c₀ + ((f - algebraMap K L a) * u + z * v + algebraMap K L μ * r) := by
  obtain ⟨c₀, c₁, x', e, h1, h2⟩ := c.flat ν hx
  have ht := w832197 (f := f) a
  have hx' : x' ∈ w163803 W.toSubring f := by
    have := sub_mem hx (add_mem (w264471 (R := W.toSubring) c₀.2) (mul_mem ht (w264471 c₁.2)))
    rwa [e, add_sub_cancel_left] at this
  have r₀ := w664590 c.one (w284075.1 h1).2
  set α : ∀ b' : v782116 L W, b'.1.v760515 := fun b' => if b.v807956 f = b'.v807956 f ∧ b' ≠ b then
    algebraMap _ _ (b.2.ev (b.1.v040221 x' / b.1.v040221 z)) else if b'.ring.valuation (f - algebraMap K L a) < 1 then
      b'.1.v040221 x' / b'.1.v040221 z else 0 with hα
  obtain ⟨v, w573381, h⟩ := w324956 ν (w208114 ν.tr a) α (fun b' => b'.2.1 (b'.1.v040221 (f - algebraMap K L a)))
    (fun b' w456038 w475049 => ⟨by
      simp only [hα]
      split_ifs with w674330 w399631
      · exact w425345 _ _
      · by_cases e : b.v807956 f = b'.v807956 f
        · obtain rfl : b' = b := by simpa [e] using w674330
          exact r₀
        · rw [map_div₀, c.unit' w456038 w399631 e, div_one]; exact w957086 ν.tr w475049 hx'
      · simp, by simp [w114687 w456038]⟩) fun b₁ n₁ b₂ n₂ k e => by
      by_cases i : b.v807956 f = b₁.v807956 f
      · have (b' : v782116 L W) (i : b.v807956 f = b'.v807956 f) : b'.2.ev (α b') = b.2.ev (b.1.v040221 x' / b.1.v040221 z) := by
          rcases eq_or_ne b' b with rfl | ne
          · simp [hα, c.lt]
          · exact b'.2.w362701 (by simp [hα, i, ne])
        rw [this _ i, this _ (i.trans e)]
      · have i' : ¬ b.v807956 f = b₂.v807956 f := e ▸ i
        have l := w041859 ν.tr (w324472 b₁) k ht
        simp only [hα, i, i', false_and, if_false]
        by_cases j : b₁.ring.valuation (f - algebraMap K L a) < 1
        · rw [if_pos j, if_pos (w564741 ν.tr (w324472 b₁) (w324472 b₂) e l j)]
          exact w108987 ν.tr k e hx' c.mem (c.unit' (ν.on _ n₁) j i)
        · rw [if_neg j, if_neg fun j' => j (w564741 ν.tr (w324472 b₂) (w324472 b₁) e.symm
            (show _ ∈ b₂.v807956 f from e ▸ l) j'), (b₁.2.w406644 (by simp)).2 (by simp),
            (b₂.2.w406644 (by simp)).2 (by simp)]
  obtain ⟨u, hu, μ, hμ, r, hr, e'⟩ := w258714 ν a (sub_mem hx' (mul_mem c.mem w573381)) fun b' w456038 w475049 => by
    have k := w602033 w475049
    have := h b' ⟨w456038, w475049⟩ w456038 k
    rw [b'.1.w286203 (w046100 ν.tr w456038 hx') (w046100 ν.tr w456038 (mul_mem c.mem w573381)),
      b'.1.w574632 (w046100 ν.tr w456038 c.mem) (w046100 ν.tr w456038 w573381)]
    by_cases i : b.v807956 f = b'.v807956 f ∧ b' ≠ b
    · refine b'.2.1.map_sub_lt (h2 b' w456038 i.2 i.1) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right' (w957086 ν.tr k w573381)).trans_lt (c.two b' w456038 i.2 i.1).1
    · simp only [hα, i, w475049, if_true, if_false] at this
      have z0 : b'.1.v040221 z ≠ 0 := by
        by_cases e : b.v807956 f = b'.v807956 f
        · obtain rfl : b' = b := by simpa [e] using i
          exact (w861821 c.one).1
        · exact fun z0 => by simpa [z0] using c.unit' w456038 w475049 e
      rw [b'.2.1.map_sub_swap, ← mul_div_cancel₀ (b'.1.v040221 x') z0, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left' (w957086 ν.tr k c.mem)).trans_lt this
  exact ⟨c₀, μ, hμ, u + algebraMap K L c₁, add_mem hu (w264471 c₁.2), v, w573381, r, hr, by
    linear_combination e + e'⟩

end w439130.v240138.w235297
