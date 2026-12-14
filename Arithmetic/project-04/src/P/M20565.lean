import P.M33989
import P.M03905
set_option autoImplicit false

noncomputable section
namespace w258468.w001652.W
open IntermediateField GT w740347.w196953.J Set Module w803620 w803620.w110002
open w258468.w042239 (w761499 w236851 w763651 low w641148)
open Fintype (card)
open w848704 (w687479)
theorem w923779 {j x c n : ℕ} (hc : w258468.W.w488775 7 j x c) (hn : n ≤ x) : w258468.W.w488775 7 (j + 8) x ((n + 1) * (2 * (c + 1) * (n + 3) * (n + 1)) ^ n + 2 * (c + 1) * (n + 3) + n) := by
  have t : w258468.W.w488775 7 (j + 1 + 1 + 1) x (2 * (c + 1) * (n + 3)) := .mul (.mul .v952775 (.v639272 hc)) (.v639272 (.v570375 hn))
  exact w258468.W.w488775.add (.add (.mul (.v639272 (.v570375 hn)) (.pow (.mul t (.v639272 (.v570375 hn))) (.v570375 hn))) (t.mono (by omega))) (.v570375 hn)
theorem w861019 {C : ℕ → ℕ → ℕ} (w591178 : ∀ n m, C n m ≤ w258468.W.E 100 (n + m)) {B : ℕ → ℕ} (w010438 : ∀ s, B s ≤ w258468.W.E (100 ^ 7) s) : ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ w258468.W.E (100 ^ 8) (n + m)) ∧
    ∀ n m, 0 < f n m ∧ ∃ s, n ≤ s ∧ 2 * (C n m + 1) * (n + 3) ≤ s ∧ (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n ≤ s ∧ ∀ l > 0, l ≤ 2 * C n m ∨ l ≤ B s → l ∣ f n m := by
  refine ⟨fun n m => (C n m + C n m + B ((n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n)).factorial, fun n m => w258468.W.w488775.mono (w258468.W.w488775.v236714 (w258468.W.w488775.add ((w258468.W.w488775.add (w591178 n m) (w591178 n m)).mono (by norm_num))
    (w258468.W.w488775.v987712 (w010438 _) (w923779 (w591178 n m) (Nat.le_add_right n m))))) (by norm_num), fun n m => ⟨Nat.factorial_pos _, (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n, Nat.le_add_left _ _, (Nat.le_add_left _ _).trans (Nat.le_add_right _ _),
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), fun l w702372 h => Nat.dvd_factorial w702372 (h.elim (fun a => (a.trans_eq (two_mul _)).trans (Nat.le_add_right _ _)) fun a => a.trans (Nat.le_add_left _ _))⟩⟩
theorem w411932 (w263240 : w258468.W.w835588) (w244963 : w258468.W.w543337) (w676138 : w803620.w846000) (w761743 : w803620.w942037) (w448229 : w803620.w157879) : w258468.W.w883580 := by
  obtain ⟨C, w591178, hC⟩ := w263240
  obtain ⟨B, w010438, hB⟩ := w244963
  obtain ⟨F, cF, hF⟩ := w861019 w591178 w010438
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, w131407, w684822, w398810, w269440⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ v080436 k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (w676138 k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (w761743 k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (w761743 k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨w702372, lv⟩, w544947⟩ : ∃ l, (0 < l ∧ v080436 k K l) ∧ ∀ l', 0 < l' ∧ v080436 k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := w761499 lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : w707046 D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine w584089 w761743 lv (w269440 l w702372 ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := w763651 w448229 q w702372 lv e
  obtain ⟨μ, w310890, m1, w066881⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at w684822 w398810 m1 t0
  by_cases v : ∀ b > 0, finrank k (w392597 D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n w131407 x D L c n0 f top ?_ ⟨w702372.trans_le lL, c0, w236851 hc hx, fun b w277002 => ?_⟩ False.elim))
    · rcases w361913 x _ _ (w761743 k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (w981738 _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (w641148 t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans w398810, p⟩
    · rw [Fintype.card_fin]
      exact (v b w277002).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b w684822) n)
  · push Not at v
    obtain ⟨b, w277002, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ w310890 _ _ (Nat.mul_pos t0 w277002) (m1 b) v
    exact .inl (w066881 ((w544947 l' ⟨p0, p2⟩).trans p1))
end w258468.w001652.W
