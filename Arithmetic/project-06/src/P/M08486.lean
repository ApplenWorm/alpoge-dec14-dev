module
public import P.M41613
import P.M35996
import P.M83746

@[expose] public section

noncomputable section
namespace w439130.w534333
open MvPolynomial w439130.V w439130.V.w618655

namespace w269567

theorem w385598 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    w854558 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

theorem w570091 {K : Type} [Field K] [CharZero K] {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) (x : K) (y : Fin n → K) :
    ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim x y := by
  intro h
  have h1 := h.cardinalMk_le_trdeg
  rw [← ht.cardinalMk_eq_trdeg] at h1
  simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1
  have h2 : n + 1 ≤ n := by exact_mod_cast h1
  omega

theorem w674360 {G : ℕ → ℕ} (hD : v074912.v834387 G) {K : Type} [Field K] [CharZero K] {n m : ℕ}
    {t b y : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (hb : AlgebraicIndependent ℚ b) (hm : n + 1 ≤ m)
    (hy : ∀ l, w854558 m b (y l)) {x : K} (hx : w854558 m b x) : w854558 (G m) y x := by
  let E : w198150 := ⟨K, Fin n, b, hb⟩
  refine hD E m (Option (Fin n)) (fun o => o.elim x y) ⟨?_, ?_, ?_⟩ (w570091 ht x y)
  · change Fintype.card (Fin n) ≤ m
    rw [Fintype.card_fin]
    omega
  · rw [Fintype.card_option, Fintype.card_fin]
    exact hm
  · rintro (_ | l)
    exacts [hx, hy l]

end w269567

theorem w590617 : w269567 := by
  intro hS G G' hL w080602 g K _ _ n z z' w477261 hz' w583515
  have hD : v074912.v834387 G := w080602.2.2.1
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := w477261
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  have fwd : ∀ m, g ≤ m → n + 1 ≤ m → ∀ x, w854558 m z x → w854558 (G m) z' x := fun m hgm hnm x hx =>
    w269567.w674360 hD hb hz hnm (fun l => w056610.w637777.w968506 hgm (w583515 l)) hx
  have w808970 : ∀ l, w854558 (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (by omega) (z l)
      (w056610.w637777.w968506 (by omega) (w269567.w385598 z l))
  have w839725 : ∀ b, b + 2 ≤ G b := hG.w188650
  have w417284 : ∀ h, G (h + 1) ≤ G' h := fun h =>
    hL.le (i := 2) (show G (h + 1) ≤ G (G h) from hG.1 (by have := w839725 h; omega)) (by norm_num)
  refine ⟨⟨hz', hn.trans (hL.le (i := 0) le_rfl (by norm_num)), s, hs.trans (hL.le (i := 0) le_rfl (by norm_num)),
    w, fun l => w056610.w637777.w968506 (w417284 g) (fwd (g + 1) (by omega) (by omega) (w l)
      (w056610.w637777.w968506 (by omega) (hw l))), hgen⟩, fun h hh x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact w056610.w637777.w968506 (w417284 h)
      (fwd (h + 1) (by omega) (by omega) x (w056610.w637777.w968506 (by omega) hx))
  · have w420040 : h + 1 ≤ G (h + 1) := by have := w839725 (h + 1); omega
    have w266882 := w269567.w674360         hD hb hz' (m := G (h + 1)) (by omega)
      (fun l => w056610.w637777.w968506     (hG.1 (by omega)) (w808970 l))
      (w056610.w637777.w968506              (by omega) hx)
    refine w056610.w637777.w968506          ?_ w266882
    exact hL.le (i := 3) (show G (G (h +    1)) ≤ G (G (G h)) from hG.1 (hG.1 (by have := w839725 h; omega)))
      (by norm_num)

end w439130.w534333
