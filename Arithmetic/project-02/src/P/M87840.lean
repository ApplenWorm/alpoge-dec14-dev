import P.M31453

noncomputable section
namespace w439130.v240138.w821615
open w563048.V
open scoped Classical

theorem v208596 {α : Type} {s : Set α} (hs : s.Finite) (g : α → ℤ) :
    ∑ᶠ V ∈ s, g V = ∑ V ∈ hs.toFinset, g V :=
  finsum_mem_eq_finite_toFinset_sum g hs

theorem w818107 {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {y : β} (hy : y ∈ N.image φ) :
    2 ≤ (N.filter fun a => φ a = y).card := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨b', hb', ne, e⟩ := h2 b hb
  have : ({b, b'} : Finset α) ⊆ N.filter (fun a => φ a = φ b) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hb, rfl⟩
    · exact Finset.mem_filter.2 ⟨hb', e⟩
  have := Finset.card_le_card this
  rwa [Finset.card_pair ne.symm] at this

theorem w047795 {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) :
    2 * (N.image φ).card ≤ N.card := by
  rw [Finset.card_eq_sum_card_image φ N, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun y hy => w818107 N φ h2 hy

theorem w405550 {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {w747348 w583709 w462446 : α} (m1 : w747348 ∈ N) (w066881 : w583709 ∈ N)
    (w894543 : w462446 ∈ N) (w829801 : w747348 ≠ w583709) (w776189 : w462446 ≠ w747348) (n32 : w462446 ≠ w583709)
    (e2 : φ w747348 = φ w583709) (w694113 : φ w747348 = φ w462446) : 2 * (N.image φ).card + 1 ≤ N.card := by
  have key : ∑ _y ∈ N.image φ, 2 < ∑ y ∈ N.image φ, (N.filter fun a => φ a = y).card := by
    refine Finset.sum_lt_sum (fun y hy => w818107 N φ h2 hy) ⟨φ w747348, Finset.mem_image_of_mem φ m1, ?_⟩
    have : ({w747348, w583709, w462446} : Finset α) ⊆ N.filter (fun a => φ a = φ w747348) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨m1, rfl⟩
      · exact Finset.mem_filter.2 ⟨w066881, e2.symm⟩
      · exact Finset.mem_filter.2 ⟨w894543, w694113.symm⟩
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨w747348, w583709, w462446, w829801, w776189.symm, n32.symm, rfl⟩] at this
    omega
  rw [Finset.sum_const, smul_eq_mul] at key
  rw [Finset.card_eq_sum_card_image φ N]
  omega

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
  {W : ValuationSubring K} {f : L} (h : w642568) (hW : ∀ q : ℚ, (q : K) ∈ W) {m : ℕ}
  {Q : Fin m → v921748 K L} (ν : w984841 W f Q)

include h hW ν in
theorem triv : ∃ c : w590459 W f, c.D = 0 ∧ ∀ V, c.E V = 0 := by
  obtain ⟨c, -⟩ := (h.sections K L W hW f ν.tr).2.1
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-1)
  exact ⟨c', by rw [hD]; simp, fun V => by rw [hE]; simp⟩

include h hW ν in
theorem v480196 (c : w590459 W f) : ∃ c' : w590459 W f, c'.D = -c.D ∧ ∀ V, c'.E V = -c.E V := by
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-2)
  exact ⟨c', by rw [hD]; abel, fun V => by rw [hE]; abel⟩

include h hW ν in
theorem w733344 (N' : Finset (v782116 L W)) (hN' : ∀ b ∈ N', b.1 ∈ w037300 W f) :
    ∑ᶠ V ∈ w037300 W f, (V.g - 1) + N'.card ≤ ((w236986 K L : ℤ) - 1) + (N'.image fun b => b.v807956 f).card := by
  obtain ⟨c, hD, hE⟩ := triv h hW ν
  have := h.w252323 K L W hW f ν.tr c N' hN'
  simp only [hD, hE, map_zero, zero_add, finsum_zero] at this
  linarith

include h hW ν in
theorem w852761 : 2 * ∑ᶠ V ∈ w037300 W f, (V.g - 1) + ν.N.card = 2 * (w236986 K L : ℤ) - 2 ∧
    ν.N.card = 2 * (ν.N.image fun b => b.v807956 f).card := by
  have hfin := (h.closure K L W hW f ν.tr).1
  have h1 := w733344 h hW ν ν.N ν.on
  have h2 := w047795 ν.N (fun b => b.v807956 f) ν.pair
  have h3 := ν.count
  have e : ∑ᶠ V ∈ w037300 W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ w037300 W f, (V.g - 1) := by
    rw [v208596 hfin, v208596 hfin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h3
  constructor <;> omega

include h hW ν in
theorem w593373 {b b' : v782116 L W} (hb : b.1 ∈ w037300 W f) (hb' : b'.1 ∈ w037300 W f) (hl : b.v807956 f = b'.v807956 f)
    (w713276 : b ≠ b') : b ∈ ν.N := by
  have hc := w852761 h hW ν
  by_contra w369194
  by_cases w882542 : b' ∈ ν.N
  · have := w733344 h hW ν (insert b ν.N) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · exact ν.on x hx)
    rw [Finset.card_insert_of_notMem w369194, Finset.image_insert,
      Finset.insert_eq_of_mem (Finset.mem_image.2 ⟨b', w882542, hl.symm⟩)] at this
    push_cast at this
    omega
  · have := w733344 h hW ν (insert b (insert b' ν.N)) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb'
      · exact ν.on x hx)
    have c1 : (insert b (insert b' ν.N)).card = ν.N.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [w713276, w369194]), Finset.card_insert_of_notMem w882542]
    have c2 : ((insert b (insert b' ν.N)).image fun b => b.v807956 f).card ≤
        (ν.N.image fun b => b.v807956 f).card + 1 := by
      rw [Finset.image_insert, Finset.image_insert, hl, Finset.insert_idem]
      exact Finset.card_insert_le _ _
    rw [c1] at this
    push_cast at this
    omega

end w821615

theorem w480640 (h : w642568) : v307400 := by
  unfold v307400 w982209 w253974 w373576
  intro K L _ _ _ _ _ _ W hW f m Q ν
  have hc := w821615.w852761 h hW ν
  have hfin := (h.closure K L W hW f ν.tr).1
  refine ⟨?_, fun b b' hb hb' hl w713276 => ?_, fun c => ?_, ?_⟩
  · have e : ∑ᶠ V ∈ w037300 W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ w037300 W f, (V.g - 1) := by
      rw [w821615.v208596 hfin, w821615.v208596 hfin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    omega
  · have w369194 := w821615.w593373 h hW ν hb hb' hl w713276
    refine ⟨w369194, fun b'' w549568 w033420 => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    have w882542 := w821615.w593373 h hW ν hb' hb hl.symm (Ne.symm w713276)
    have w330989 := w821615.w593373 h hW ν w549568 hb w033420.symm hcon.1
    have := w821615.w405550 ν.N (fun b => b.v807956 f) ν.pair w369194 w882542 w330989 w713276 hcon.1 hcon.2 hl w033420
    omega
  · obtain ⟨c', hD', w745764⟩ := w821615.v480196 h hW ν c
    have g1 := h.w252323 K L W hW f ν.tr c ν.N ν.on
    have g2 := h.w252323 K L W hW f ν.tr c' ν.N ν.on
    simp only [hD', w745764, map_neg] at g2
    simp only [w821615.v208596 hfin] at g1 g2 hc ⊢
    rw [Finset.sum_neg_distrib] at g2
    omega
  · have hloc : ∀ U, w652623 W U → v807956 W f⁻¹ U = v807956 W f U := fun U hU =>
      (h.w868155 K L W hW f ν.tr U hU).2.1
    have hcs : w037300 W f⁻¹ = w037300 W f := (h.closure K L W hW f ν.tr).2.2.1
    have hbl : ∀ b : v782116 L W, b.v807956 f⁻¹ = b.v807956 f := fun b => hloc _ ((h.basic K L W hW).2.2.2.1 b).1
    refine ⟨⟨ν.N, ν.w538610, fun c => ν.tr (IsAlgebraic.inv_iff.1 c), ?_, ?_, ?_, ν.off, ν.inj, ?_, ?_⟩,
      rfl, rfl⟩
    · intro b hb
      rw [hcs]
      exact ν.on b hb
    · intro j
      rw [hcs]
      exact ν.w256846 j
    · intro b hb
      obtain ⟨b', h1, h2, h3⟩ := ν.pair b hb
      exact ⟨b', h1, h2, by rw [hbl, hbl, h3]⟩
    · intro j
      rw [hbl, hloc _ ((h.basic K L W hW).2.2.2.2 (Q j)).1]
      exact ν.centre j
    · rw [hcs]
      exact ν.count

end w439130.v240138
