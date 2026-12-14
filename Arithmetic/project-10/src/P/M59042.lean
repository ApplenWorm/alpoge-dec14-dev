module

public import P.M59938
import P.M56687

@[expose] public section

open Finset Filter Topology

namespace w357961

open w080086

def w474805 : Set Flat := {G | G.w078039 ∧ G.w735106}

theorem w814154 (F : Flat) (hF : F ∈ w474805) (L : List (w048932 v297605)) (δ κ : ℝ) (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → v297605) (e : w651222 → Λ) (π : v297605 → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = w246940 l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : w048932 v297605) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.v818434 ≤ N →
        (∀ G ∈ w474805, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          w451035 w724855.v233276 (push e (w412903 (Fin w))) (w595371 (w857491 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (w156992 b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : w048932 v297605 := w156992 (fun _ : Unit → Unit => (1 : ℚ)) fun _ => 0
  have w313712 : one.T ≠ 0 := fun h => one_ne_zero (congrFun h fun _ => ())
  have hmem : ∀ i, (one :: L).get i = one ∨ (one :: L).get i ∈ L := fun i => List.mem_cons.1 (List.get_mem _ i)
  have hball : ∀ l, l = one ∨ l ∈ L → ∀ v, ‖l.y v‖ ≤ 1 := by
    rintro l (rfl | hl)
    exacts [fun _ => by simp [one], hL l hl]
  have : Subsingleton ((one :: L).get ⟨0, L.length.succ_pos⟩).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, w041845, hB, h⟩ := Liouville.w103917 F hF.1 hF.2 (one :: L).get
    (fun i => hball _ (hmem i)) (i₀ := ⟨0, L.length.succ_pos⟩) w313712 hδ hκ
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, B, he, hπ, w041845, hB, fun x N v hx h0 hy hN hn w573381 =>
    h x N v hx h0 hy hN hn fun G hG hG' hl => w573381 G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_cons_of_mem one hl')
  exact hl i

theorem w131036 (F : Flat) (hF : F ∈ w474805) (L : List (w048932 v297605)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) : ∃ C : ℝ, ∀ (x : w048932 v297605) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.v818434 ≤ N →
      (∀ G ∈ w474805, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.w407020 x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, w041845, hB, H1⟩ := w814154 F hF L δ (κ / 3) hL hδ (by positivity)
  refine ⟨10 * B + 1, fun x N v s H hx h0 hy hN hn w573381 ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hle, hY, hb', hw', w107972⟩ := H1 x N v hx h0 hy hN hn w573381
  have w213400 : (1 : ℝ) ≤ ϱ := by exact_mod_cast w041845
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have a1 := ha.move (N := N) (r := κ / 3) hn (pos ∘ π ∘ x.y) (by positivity) fun u => by
    rw [F.w749239]; exact hπ _ (hy u)
  have hε : 0 < min (κ / 3) 1 := by positivity
  have a2 := (v412880.w407020.push (π ∘ x.y) (y := pos) a1).w857491 (hx.push _) w041845 hε
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hX : ∑ _p : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have w713276 : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      obtain ⟨z, -⟩ := Function.ne_iff.1 h0
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    have h1 : Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) = ϱ * x.v818434 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
      push_cast
      rw [Real.log_pow, Real.log_prod fun u _ => w713276 u, w048932.v818434]
    rw [sum_const, card_univ, nsmul_eq_mul, h1, ← mul_assoc, mul_comm _ (ϱ : ℝ)]
    exact mul_le_mul hB hn x.w099673.v479103 hB0
  have hc : 10 * (B * N) ≤ ϱ * ((10 * B + 1) * N) - min (κ / 3) 1 := by
    have h1 : 0 ≤ (10 * B + 1) * N := by positivity
    nlinarith [min_le_right (κ / 3) 1]
  have := F.subst hF.1 pos e he hb hle hX hY hb' (by simpa using hw') hc a2
  rw [Fintype.card_fin] at this
  have h2 : min (κ / 3) 1 ≤ ϱ * (κ / 3 * N) := by
    have h3 : κ / 3 * 1 ≤ κ / 3 * N := by gcongr
    nlinarith [min_le_left (κ / 3) 1]
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le w213400)
  linarith

theorem w303269.w549186 (h : w873584) : Nonempty w039973 := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G₀, h1, -, h2⟩ := F₀.v951689
  have hK : IsClosed w474805 := (w065526 _).inter w197024
  obtain ⟨F, hF, w159613⟩ := w389242 hK ⟨G₀, h2 _ hF₀, h1⟩
  refine ⟨⟨w474805, hK, fun _ hG => hG.2, F, hF, w159613, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := w131036 F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx h0 hy hN hn hS w573381 ha => ?_⟩
  obtain ⟨A, hA, -, hE⟩ := w048932.w185712.v720589 (T := x.T) (y := x.y) hn
  have := hC (w156992 (fun z : ∀ u, A u => x.T fun u => z u) x.y) N v _ _ (fun z => hx _) (hE.1.v163401.v915263 h0) hy hN
    (by simpa [w048932.v818434] using hA) (fun G hG hl => (w573381 G hG hl).trans_eq (G.congr hE x.y))
    ((ha.w672134 hx hS (half_pos hκ)).v243971 A)
  nlinarith

end w357961
