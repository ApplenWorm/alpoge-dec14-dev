import P.M39371
import P.M37035

namespace w439130.w705092.Cone.w412614
open w439130.V.w618655

private theorem w833966 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b < G b := by
  have : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b; omega

private theorem w016201 {G : ℕ → ℕ} (hG : w767388 G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (w833966 hG _).le

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (w016201 hG k b'))

private theorem v119957 {G : ℕ → ℕ} (hG : w767388 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (w496146 hG hij le_rfl)

private theorem w190007 {G : ℕ → ℕ} (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (hG.2 _)

private theorem v049081 {G : ℕ → ℕ} (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := w190007 hG (by omega) (by omega)

private theorem v904578 {G : ℕ → ℕ} (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (w190007 hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem v707039 {G : ℕ → ℕ} (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (w190007 hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem v435866 {G : ℕ → ℕ} (hG : w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (v049081 hG hx hx)

private theorem v073861 {G : ℕ → ℕ} (hG : w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem w905912 {G : ℕ → ℕ} (hG : w767388 G) {s : ℕ} (hs : 1 ≤ s) : s + 5 ≤ G s := by
  refine le_trans ?_ (hG.2 s)
  have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem w176750 {G : ℕ → ℕ} (hG : w767388 G) {Q : System} {s n i : ℕ} (hQ : Q.v074912 s) (hn : n ≤ s)
    (hi : i ≤ (n + 3) * Q.W) (hW : 0 < Q.W) :
    0 < (s * ((n + 5) * Q.E + 1) * Q.v538031 s + (n + 5) * Q.E + 1) * Q.W ∧
    0 < (s * ((n + 5) * Q.E + 1) * Q.v538031 s + i) * Q.W ∧
    s * ((s * ((n + 5) * Q.E + 1) * Q.v538031 s + (n + 5) * Q.E + 1) * Q.W) ≤
      (s + 1) * ((s * ((n + 5) * Q.E + 1) * Q.v538031 s + i) * Q.W) ∧
    (s * ((n + 5) * Q.E + 1) * Q.v538031 s + (n + 5) * Q.E + 1) * Q.W ≤ G^[10] s ∧
    G (s + Q.W + (s * ((n + 5) * Q.E + 1) * Q.v538031 s + i) * Q.W) ≤ G^[10] s ∧
    ∀ L ≤ G^[11] s, (s * ((n + 5) * Q.E + 1) * Q.v538031 s + (n + 5) * Q.E + 1) * Q.W * L +
      (s * ((n + 5) * Q.E + 1) * Q.v538031 s + i) * Q.W * L + L ≤ G^[14] s := by
  obtain ⟨w240261, -⟩ := hQ
  have hWs : Q.W ≤ s := by omega
  have w679712 : Q.N ≤ s := by omega
  have w845739 : Q.E ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have w716499 : 0 < Q.v538031 s := Nat.mul_pos hW (Nat.factorial_pos _)
  set K := (n + 5) * Q.E + 1 with hK
  set lv := Q.v538031 s with hlv
  have w120277 : s + 5 ≤ G^[1] s := w905912 hG hs1
  have l1 : ∀ x, x ≤ s + 5 → x ≤ G^[1] s := fun x hx => hx.trans w120277
  have hA1 : (Q.N + 1) ^ (s + 1) ≤ G^[2] s := v049081 hG (l1 _ (by omega)) (l1 _ (by omega))
  have hA2 : (Q.N + 1) ^ (s + 1) * (s + 1) ≤ G^[3] s := v904578 hG hA1 (v119957 hG (l1 _ (by omega)) (by norm_num))
  have w427030 : ((Q.N + 1) ^ (s + 1) * (s + 1)).factorial ≤ G^[4] s := v435866 hG hA2
  have hL : lv ≤ G^[5] s := v904578 hG (v119957 hG (l1 _ (by omega)) (by norm_num)) w427030
  have hK1 : (n + 5) * Q.E ≤ G^[2] s := v904578 hG (l1 _ (by omega)) (l1 _ (by omega))
  have hK2 : K ≤ G^[3] s := v707039 hG hK1 (v119957 hG (l1 _ (by omega)) (by norm_num))
  have w513829 : s * K ≤ G^[4] s := v904578 hG (v119957 hG (l1 _ (by omega)) (by norm_num)) hK2
  have w451196 : s * K * lv ≤ G^[6] s := v904578 hG (v119957 hG w513829 (by norm_num)) hL
  have hM1 : s * K * lv + (n + 5) * Q.E + 1 ≤ G^[7] s := by
    have := v707039 hG w451196 (v119957 hG hK2 (by norm_num))
    rw [hK] at this; omega
  have hM : (s * K * lv + (n + 5) * Q.E + 1) * Q.W ≤ G^[8] s :=
    v904578 hG hM1 (v119957 hG (l1 _ (by omega)) (by norm_num))
  have w264240 : i ≤ G^[6] s := v119957 hG (hi.trans (v904578 hG (l1 _ (by omega)) (l1 _ (by omega)))) (by norm_num)
  have he : (s * K * lv + i) * Q.W ≤ G^[8] s :=
    v904578 hG (v707039 hG w451196 w264240) (v119957 hG (l1 _ (by omega)) (by norm_num))
  have w412559 : s + Q.W + (s * K * lv + i) * Q.W ≤ G^[9] s :=
    v707039 hG (v119957 hG (v707039 hG (l1 _ (by omega)) (l1 _ (by omega))) (by norm_num)) he
  refine ⟨Nat.mul_pos (by omega) hW, Nat.mul_pos ?_ hW, ?_, v119957 hG hM (by norm_num), v073861 hG w412559, ?_⟩
  · have : 0 < s * K * lv := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) w716499
    omega
  · have h1 : s * K ≤ s * K * lv := Nat.le_mul_of_pos_right _ w716499
    have h2 : s * (s * K * lv + (n + 5) * Q.E + 1) ≤ (s + 1) * (s * K * lv + i) := by
      have : s * (s * K * lv + (n + 5) * Q.E + 1) = s * (s * K * lv) + s * K := by rw [hK]; ring
      rw [this]; nlinarith
    calc s * ((s * K * lv + (n + 5) * Q.E + 1) * Q.W) = s * (s * K * lv + (n + 5) * Q.E + 1) * Q.W := by ring
      _ ≤ (s + 1) * (s * K * lv + i) * Q.W := Nat.mul_le_mul_right _ h2
      _ = (s + 1) * ((s * K * lv + i) * Q.W) := by ring
  · intro L w624923
    have w957858 := v119957 hG hM (show 8 ≤ 11 by norm_num)
    have w655576 := v119957 hG he (show 8 ≤ 11 by norm_num)
    have := v707039 hG (v707039 hG (v904578 hG w957858 w624923) (v904578 hG w655576 w624923)) (v119957 hG w624923 (show 11 ≤ 13 by norm_num))
    exact this

end w439130.w705092.Cone.w412614
