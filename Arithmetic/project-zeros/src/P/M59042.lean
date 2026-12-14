module

public import P.M59938
import P.M56687

@[expose] public section

open Finset Filter Topology

namespace w357961

open w080086

def w474805 : Set Flat := {G | G.w078039 ∧ G.w735106}

theorem w814154 (F : Flat) (hF : F ∈ w474805) (L : List (w048932 v297605)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → v297605) (e : w651222 → Λ) (π : v297605 → Λ)
      (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = w246940 l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧
      0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : w048932 v297605) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
        x.v818434 ≤ N →
        (∀ G ∈ w474805, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧
          Integral b ∧
          w451035 w724855.v233276 (push e (w412903 (Fin w))) (w595371 (w857491 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧
          (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (w156992 b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : w048932 v297605 := ⟨Unit, fun _ => Unit, fun _ => 1, fun _ => 0⟩
  have hl : ∀ l ∈ one :: L, ∀ v, ‖l.y v‖ ≤ 1 := by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun _ => by simp [one], hL⟩
  haveI : Subsingleton ((one :: L).get 0).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, w674330, w399631, pos, e, π, ϱ, B, h1, h2, h3, h4, h5⟩ :=
    Liouville.w103917 F hF.1 hF.2 (one :: L).get (fun i => hl _ (List.get_mem _ _))
      (i₀ := 0) (fun h => one_ne_zero (congrFun h fun _ => ())) hδ hκ
  refine ⟨Λ, w674330, w399631, pos, e, π, ϱ, B, h1, h2, h3, h4, fun x N v hx hx0 hy hN w254376 w573381 =>
    h5 x N v hx hx0 hy hN w254376 fun G hG hG' w816495 => w573381 G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hl'
  exact w816495 i.succ

theorem w131036 (F : Flat) (hF : F ∈ w474805) (L : List (w048932 v297605)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C : ℝ, ∀ (x : w048932 v297605) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.v818434 ≤ N →
      (∀ G ∈ w474805, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.w407020 x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, w041845, hB, h⟩ :=
    w814154 F hF L δ (κ / 3) hL hδ (by positivity)
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  refine ⟨10 * B + 1, fun x N v s H hx hx0 hy hN w254376 w573381 ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hT, hY, w224255, hwB, w107972⟩ := h x N v hx hx0 hy hN w254376 w573381
  obtain ⟨z, -⟩ := Function.ne_iff.1 hx0
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hε : 0 < min (κ / 3) 1 := by positivity
  have w368837 : (1 : ℝ) ≤ ϱ := by exact_mod_cast w041845
  have hX : ∑ _ : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Nat.cast_prod,
      Real.log_pow, Real.log_prod fun u _ => this u, sum_const, card_univ, nsmul_eq_mul]
    have w275712 : ∑ u, Real.log (Fintype.card (x.X u)) ≤ N := w254376
    nlinarith [mul_le_mul_of_nonneg_left w275712
        (mul_nonneg (Nat.cast_nonneg ϱ) (Nat.cast_nonneg (Fintype.card Λ))),
      mul_le_mul_of_nonneg_right hB (zero_le_one.trans hN)]
  have key := F.subst hF.1 pos e he hb hT hX hY w224255 (by simpa using hwB) ?_
    (((ha.move w254376 (pos ∘ (π ∘ x.y)) (by positivity) fun u => (F.w749239 _ _).trans_le
      (hπ _ (hy u))).push _).w857491 (hx.push _) w041845 hε)
  · rw [Fintype.card_fin] at key
    have h1 : κ / 3 ≤ κ / 3 * (ϱ * N) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le w368837 hN)
    have h2 : (ϱ : ℝ) * (v - κ * N) ≤ ϱ * s := by linarith [min_le_left (κ / 3) 1]
    exact le_of_mul_le_mul_left h2 (by positivity)
  · nlinarith [min_le_right (κ / 3) 1, mul_le_mul_of_nonneg_left w368837
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * B + 1)
      (zero_le_one.trans hN))]

theorem w303269.w549186 (h : w873584) : Nonempty w039973 := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G, hG, -, w723505⟩ := F₀.v951689
  have hK : IsClosed w474805 := (w065526 w724855.v233276).inter w197024
  obtain ⟨F, hF, w159613⟩ := w389242 hK ⟨G, w723505 _ hF₀, hG⟩
  refine ⟨⟨w474805, hK, fun G hG => hG.2, F, hF, w159613, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := w131036 F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx hx0 hy hN w254376 hS w573381 ha => ?_⟩
  obtain ⟨A, hAN, hA, w512847⟩ := w048932.w185712.v720589 (T := x.T) (y := x.y) w254376
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hx0
  have := hC (w156992 (fun z : ∀ v, A v => x.T fun v => z v) x.y) N v _ _ (fun z => hx _)
    (Function.ne_iff.2 ⟨fun v => ⟨z v, hA z hz v⟩, hz⟩) hy hN (by simpa [w048932.v818434] using hAN)
    (fun G hG hl => (w573381 G hG hl).trans_eq (G.tov412880.congr w512847 x.y))
    ((ha.w672134 hx hS (half_pos hκ)).v243971 A)
  nlinarith

end w357961
