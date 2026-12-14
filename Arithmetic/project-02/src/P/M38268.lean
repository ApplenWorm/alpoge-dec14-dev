import P.M46873
import P.M95150

namespace w439130.v240138
open w563048.V IsLocalRing IntermediateField Module
open scoped Classical

namespace w494713
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {x : L}

noncomputable def triv (W : ValuationSubring K) (f : L) : w590459 W f where
  t _ := 1
  D := 0
  E _ := 0
  unit _ _ := map_one _
  w630204 Q := by simp [v921748.v121985]
  closed b _ := by simp [v921748.v121985, v005280.w668737]

variable [IsAlgClosed K] [w523590 K L] [CharZero K] (h : w298520) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem w144128 (hx : Transcendental K x) (T : Finset K) (hT : 1 < T.card) :
    ∃ (f : L) (S : Finset (v782116 L W)), Transcendental K f ∧
      (∀ b, b ∈ S ↔ b.1 ∈ w037300 W f ∧ ¬ Flat x T b.ring.toSubring) ∧
      (∀ b : v782116 L W, b.1 ∈ w037300 W f → Flat x T b.ring.toSubring → Flat x T (b.v807956 f)) ∧
      (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ ∑ᶠ V ∈ w037300 W f, (2 * V.g - 2) + S.card := by
  obtain ⟨C, a, c1, c2, w915672, w905775, w383179⟩ := w125766 (fun c c' : K => W.valuation (c - c')) T (Finset.card_pos.1 (by omega))
  let z : K → L := fun c => v957874 x (a c) (c - a c)
  have ne : ∀ c ∈ C, c - a c ≠ 0 := fun c hc => sub_ne_zero.2 (w915672 c hc).2.symm
  have w317680 : ∀ c ∈ C, Transcendental K (z c) := fun c hc => w850129 hx (ne c hc)
  obtain ⟨f, hf, w630743, w367541⟩ := h.join K L W hq (C.image z) (.image (Finset.card_pos.1 (by omega)) _)
    (Finset.forall_mem_image.2 w317680)
  have j : ∀ V, V ∈ w037300 W f ↔ ∃ c ∈ C, w492574 K V.V (z c) := fun V => by
    rw [w630743]; simp [w037300]
  have fin := (h.closure K L W hq f hf).1
  choose S hS using w482152 h hq hx T
  refine ⟨f, fin.toFinset.sigma S, hf, fun b => ?_, fun b hb => ?_, ?_⟩
  · rw [Finset.mem_sigma, fin.mem_toFinset, hS]
  · obtain ⟨c, hc, m⟩ := (j _).1 hb
    exact w397970 h hq hf b (w915672 c hc).1 m (w367541 _ ((h.basic K L W hq).2.2.2.1 b).1 _ (Finset.mem_image_of_mem z hc))
  have e1 : ∀ c ∈ C, (finrank K⟮x⟯ L : ℤ) = ∑ V ∈ fin.toFinset with w492574 K V.V (z c),
      (finrank (ResidueField W)⟮V.v040221 (z c)⟯ V.v760515 : ℤ) := fun c hc => by
    have s : w037300 W (z c) = ↑(fin.toFinset.filter fun V => w492574 K V.V (z c)) := Set.ext fun V => by
      rw [Finset.mem_coe, Finset.mem_filter, fin.mem_toFinset, j]
      exact ⟨fun m => ⟨⟨c, hc, m⟩, m⟩, fun m => m.2⟩
    rw [← w498786 (a := a c) (ne c hc), ← (h.frame K L W hq _ (w317680 c hc)).1, s, finsum_mem_coe_finset,
      Nat.cast_sum]
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.card_sigma, Nat.cast_sum, ← Finset.sum_add_distrib, ← c2,
    Nat.cast_add_one, add_sub_cancel_right, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl e1]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun V hV => ?_
  rw [← Finset.sum_filter]
  obtain ⟨c, hc⟩ := (j V).1 (fin.mem_toFinset.1 hV)
  have sub := Finset.filter_subset (fun c => w492574 K V.V (z c)) C
  obtain ⟨c₀, d1, d2, d3⟩ := w383179 _ sub ⟨c, Finset.mem_filter.2 hc⟩
  exact v820865 h hq V a _ (fun c hc => ⟨c1 (sub hc), (w915672 c (sub hc)).1⟩) (fun c hc => (Finset.mem_filter.1 hc).2)
    (fun c hc c' hc' => w905775 c (sub hc) c' (sub hc')) d1 d2 d3 (S V) fun P => (hS V P).2

end w494713
open w494713

theorem w333758 (h : w298520) : w561494 := by
  intro K L _ _ _ _ _ _ W hq m Q hQ
  obtain ⟨x, hx, -⟩ := w523590.ex (k := K) (F := L)
  obtain ⟨T₀, H⟩ := h.w145569 K L x hx
  let T : Finset K := {0, 1} ∪ T₀ ∪ Finset.univ.image fun j => (Q j).ev x
  have hT : 1 < T.card := Finset.one_lt_card.2 ⟨0, by simp [T], 1, by simp [T], zero_ne_one⟩
  obtain ⟨A, hA⟩ := w841226 hx T
  have w272274 : ∀ j, Q j ∈ A := fun j => (hA _).2 (.inr (by simp [T]))
  obtain ⟨f, S, hf, s1, s2, w624511⟩ := w144128 h hq hx T hT
  rw [(H T A hA).2 fun t ht => by simp [T, ht]] at w624511
  have w886459 := h.w252323 K L W hq f hf (triv W f) S fun b hb => ((s1 b).1 hb).1
  have fin := (h.closure K L W hq f hf).1
  have e : ∑ᶠ V ∈ w037300 W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ w037300 W f, (V.g - 1) := by
    simp only [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.mul_sum, mul_sub, mul_one]
  simp only [triv, map_zero, finsum_zero, zero_add] at w886459
  have up : ∀ U, w652623 W U → ¬ Flat x T U.toSubring → ∀ b : v782116 L W, b.1 ∈ w037300 W f → b.v807956 f = v807956 W f U →
      b ∈ S := fun U hU n b w747348 w583709 =>
    (s1 b).2 ⟨w747348, fun c => n (Flat.mono (h.w868155 K L W hq f hf U hU).2.2.1 (w583709 ▸ s2 b w747348 c))⟩
  obtain ⟨-, -, -, w971503, w643057⟩ := h.basic K L W hq
  have a1 : ∀ P ∈ A, ∃ b ∈ S, b.v807956 f = v807956 W f (w404988 W P) := fun P hP => by
    obtain ⟨b, w747348, w583709⟩ := (h.w354023 K L W hq f hf _ (w643057 P).1 ((w643057 P).2 f).1).1
    exact ⟨b, up _ (w643057 P).1 (w266227 h hq (Finset.card_pos.1 (by omega)) P ((hA P).1 hP)) b w747348 w583709, w583709⟩
  obtain ⟨inj, N, n1, w570428, w074350, w809400⟩ := v776834 S A (fun b => b.v807956 f) (fun P => v807956 W f (w404988 W P)) a1 (fun b hb => by
    have n := ((s1 b).1 hb).2
    exact by_contra fun c => n (w985267 h hq hx hf b
      (fun b' w747348 w583709 => by_contra fun d => c (.inl ⟨b', up _ (w971503 b).1 n b' w747348 w583709, d, w583709⟩))
      fun P p1 p2 => c (.inr ⟨P, (hA P).2 p2, p1⟩))) (by omega)
  choose μ m1 w066881 using fun j => a1 _ (w272274 j)
  exact ⟨f, ⟨⟨N, μ, hf, fun b hb => ((s1 b).1 (n1 hb)).1, fun j => ((s1 _).1 (m1 j)).1, w074350,
    fun j c => w809400 _ c _ (w272274 j) (w066881 j).symm,
    fun j j' c => hQ (inj (w272274 j) (w272274 j') ((w066881 j).symm.trans (c ▸ w066881 j'))), w066881, by omega⟩⟩⟩

end w439130.v240138
