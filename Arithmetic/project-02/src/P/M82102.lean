module
public import P.M45519
public import P.M57073

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w116109

theorem w489491 {G : ℕ → ℕ} (hG : v074912.v801307 G) (hG' : w767388 G) (S : w192698) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {L : Type} [Field L] [CharZero L] [Algebra S.k L] {τ : Type} [Fintype τ] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {η : S.G.v294081 L} {x : Fin (S.r + 1) → L} (hx : η.v753664 x)
    (hs : ∀ l, w854558 g y (x l)) {a : ℤ} (ha : a.natAbs ≤ g) :
    ∃ o z, S.ω.w402805 o z ∧ (a • η).v753664 z ∧ ∀ l, w854558 (G^[3 * g + 2] g) y (z l) := by
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨-, z, -, hz, hzs⟩ := S.w388779 hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne) hx hs
    obtain ⟨o, w, hw, w106157, hws⟩ := S.w651354 hG hG' (hS.mono (hG'.w016201 _ g)) hy hz hzs
    have e : a = -((a.natAbs : ℕ) : ℤ) := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by linarith : 0 ≤ -a), neg_neg]
    refine ⟨o, w, hw, ?_, fun l => (hws l).mono ?_⟩
    · rw [e, neg_zsmul, natCast_zsmul]; exact w106157
    · rw [← Function.iterate_add_apply]; exact hG'.w324033 (by omega) le_rfl
  · subst h
    obtain ⟨o, z, hz, hPz, hzs⟩ := S.w783457 hG hS hy hx hx hs hs
    refine ⟨o, z, hz, by simpa using hPz, fun l => (hzs l).mono ?_⟩
    exact hG'.w324033 (i := 1) (by omega) le_rfl
  · obtain ⟨o, z, hz, hPz, hzs⟩ := S.w388779 hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne') hx hs
    refine ⟨o, z, hz, ?_, fun l => (hzs l).mono (hG'.w324033 (by omega) le_rfl)⟩
    have e : a = ((a.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg h.le).symm
    rw [e, natCast_zsmul]
    exact hPz

end w116109

open w116109 in
theorem w541512 : w132513 := by
  intro G G' w513829 hT S g θ hS Ω _ _ _ _ τ _ v n η b a hcard w573381 hη
  have hG' : w767388 G := w513829.1
  have hR : v074912.v801307 G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hy : AlgebraicIndependent ℚ v := (S.w588566 v).1 w573381
  have w220495 : ∀ i, ∃ o z, S.ω.w402805 o z ∧ (a i • η i).v753664 z ∧ ∀ l, w854558 (G^[3 * g + 2] g) v (z l) :=
    fun i => w489491 hR hG' S hS hy (hη i).1 (hη i).2.2 (hη i).2.1
  choose o z hz hPz hzs using w220495
  have hM : g ≤ G^[3 * g + 2] g := hG'.w016201 _ g
  obtain ⟨o', y, hy', w595624, w336925⟩ :=
    S.w370454 hR hG' (hS.mono hM) hy (Nat.succ_pos n) (fun i => a i • η i) z hPz hzs
  refine ⟨o', y, hy', w595624, fun l => (w336925 l).mono ?_⟩
  have hn : n ≤ g := by omega
  have w911673 : 6 * (g + 1) ≤ G^[2 + 1] g :=
    hG'.v904578 (by have := hG'.w397981 g; omega) (by have := hG'.w877084 2 g; omega)
  have hle : 3 * (n + 1) + (3 * g + 2) ≤ G^[99] g := by
    have := hG'.up w911673 (j := 99) (by norm_num); omega
  rw [← Function.iterate_add_apply]
  exact (hG'.w519721 hle).trans (by simpa using w513829.2 g)

end w387988.w430892
