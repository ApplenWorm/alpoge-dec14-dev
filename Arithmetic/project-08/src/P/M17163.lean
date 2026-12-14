module
public import P.M35996

@[expose] public section

namespace w387988.Integral
open w439130.V.w618655

def w739338 (G : ℕ → ℕ) (d H : ℕ) : ℕ :=
  let g := 10 ^ 4 * (40400 * (G d + 1) + 1)
  let B := 25 + 6 * H + 4 * G g
  let D := G d * (1 + 10100 * (1 + B) + H)
  2 * G g + 20 + G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2

private lemma v119957 {G : ℕ → ℕ} (hG : w767388 G) {b x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] b)
    (hij : i ≤ j := by norm_num) : x ≤ G^[j] b :=
  hx.trans ((w174552 G hG).2.2.2.1 i j b b hij le_rfl)

private lemma w496556 {G : ℕ → ℕ} (hG : w767388 G) (b c : ℕ) (hc : c ≤ 10 ^ 9 := by norm_num) :
    c ≤ G^[3] b :=
  hc.trans ((w174552 G hG).2.2.2.2.2.1 b)

private lemma w877084 {G : ℕ → ℕ} (hG : w767388 G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x + y ≤ G^[k + 1] b :=
  ((w174552 G hG).2.2.2.2.1 k b x y (v119957 hG k hx hi) (v119957 hG k hy hj)).1

private lemma w475500 {G : ℕ → ℕ} (hG : w767388 G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x * y ≤ G^[k + 1] b :=
  ((w174552 G hG).2.2.2.2.1 k b x y (v119957 hG k hx hi) (v119957 hG k hy hj)).2.1

private lemma w466590 {G : ℕ → ℕ} (hG : w767388 G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x ^ y ≤ G^[k + 1] b :=
  ((w174552 G hG).2.2.2.2.1 k b x y (v119957 hG k hx hi) (v119957 hG k hy hj)).2.2.1

private lemma w114545 {G : ℕ → ℕ} (hG : w767388 G) {b x i : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hi : i ≤ k := by norm_num) : G x ≤ G^[k + 1] b :=
  ((w174552 G hG).2.2.2.2.1 k b x x (v119957 hG k hx hi)
    (v119957 hG k hx hi)).2.2.2.2.2

theorem w685469 {G G' : ℕ → ℕ} (h : Lift G G') (d H : ℕ) :
    d * (w739338 G d H + 1) + 5 ≤ G' (d + H) := by
  obtain ⟨hG, hG'⟩ := h
  have hd : d ≤ G^[0] (d + H) := Nat.le_add_right d H
  have hH : H ≤ G^[0] (d + H) := Nat.le_add_left H d
  have w779249 : G d ≤ G^[0 + 1] (d + H) := w114545 hG 0 hd
  have hg : 10 ^ 4 * (40400 * (G d + 1) + 1) ≤ G^[6 + 1] (d + H) :=
    w475500 hG 6 (w496556 hG _ (10 ^ 4)) (w877084 hG 5
      (w475500 hG 4 (w496556 hG _ 40400) (w877084 hG 3 w779249 (w496556 hG _ 1)))
      (w496556 hG _ 1))
  have w048693 : G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[7 + 1] (d + H) := w114545 hG 7 hg
  have hB : 25 + 6 * H + 4 * G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[9 + 1] (d + H) :=
    w877084 hG 9 (w877084 hG 4 (w496556 hG _ 25)
      (w475500 hG 3 (w496556 hG _ 6) hH)) (w475500 hG 8 (w496556 hG _ 4) w048693)
  simp only [w739338]
  generalize 10 ^ 4 * (40400 * (G d + 1) + 1) = g at w048693 hB ⊢
  generalize 25 + 6 * H + 4 * G g = B at hB ⊢
  have hB' : 10100 * (1 + B) ≤ G^[11 + 1] (d + H) :=
    w475500 hG 11 (w496556 hG _ 10100) (w877084 hG 10 (w496556 hG _ 1) hB)
  have hA : 1 + 10100 * (1 + B) ≤ G^[12 + 1] (d + H) := w877084 hG 12 (w496556 hG _ 1) hB'
  have hD : G d * (1 + 10100 * (1 + B) + H) ≤ G^[14 + 1] (d + H) :=
    w475500 hG 14 w779249 (w877084 hG 13 hA hH)
  generalize G d * (1 + 10100 * (1 + B) + H) = D at hD ⊢
  have h2g : 2 * G g ≤ G^[8 + 1] (d + H) := w475500 hG 8 (w496556 hG _ 2) w048693
  have hE : 10100 * (1 + B) + H + 2 * D + 2 * G g + 10 ≤ G^[18 + 1] (d + H) :=
    w877084 hG 18 (w877084 hG 17 (w877084 hG 16 (w877084 hG 12 hB' hH)
      (w475500 hG 15 (w496556 hG _ 2) hD)) h2g) (w496556 hG _ 10)
  have hsq : G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2 ≤
      G^[23 + 1] (d + H) :=
    w466590 hG 23 (w114545 hG 22 (w877084 hG 21 hd (w475500 hG 20
      (w496556 hG _ 100) (w877084 hG 19 hA hE)))) (w496556 hG _ 2)
  have hS := w877084 hG 24 (w877084 hG 9 h2g (w496556 hG _ 20)) hsq
  have hT := w877084 hG 27 (w475500 hG 26 hd (w877084 hG 25 hS
    (w496556 hG _ 1))) (w496556 hG (d + H) 5)
  exact (v119957 hG 99 hT).trans (hG' _)

end w387988.Integral
