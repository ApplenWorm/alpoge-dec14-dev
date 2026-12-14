module
public import P.M51105

@[expose] public section

namespace w439130.V.w618655.v477383

private theorem w758337 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w028071 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 2 * b ≤ G b := by
  nlinarith [w758337 hG b]

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have w547274 : ∀ l c, c ≤ G^[l] c := by
    intro l
    induction l with
    | zero => exact fun c => le_rfl
    | succ l ih =>
      intro c
      rw [Function.iterate_succ_apply']
      exact (ih c).trans (by linarith [w028071 hG (G^[l] c)])
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (w547274 l b)

private theorem w206277 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : (b + 2) ^ 8 ≤ G^[2] b := by
  have h1 := w758337 hG b
  have h4 : 4 ≤ G b + 2 := by
    have : 2 ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  calc (b + 2) ^ 8 = ((b + 2) ^ 2) ^ 4 := by ring
    _ ≤ (G b + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) h4
    _ ≤ G^[2] b := hG.2 (G b)

private theorem w545739 (b : ℕ) : 16 * (b + 2) ^ 4 ≤ (b + 2) ^ 8 := by
  have h : 2 ^ 4 ≤ (b + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 16 * (b + 2) ^ 4 ≤ (b + 2) ^ 4 * (b + 2) ^ 4 := Nat.mul_le_mul_right _ h
    _ = (b + 2) ^ 8 := by ring

private theorem w140807 {B : ℕ} (hB : 2 ≤ B) (c : ℕ)
    (hc : c ≤ 12 * B ^ 3 + 4 * B ^ 2 + 8 * B + 1) : c ≤ 16 * B ^ 4 := by
  have h3 : 2 * B ^ 3 ≤ B ^ 4 := by
    rw [pow_succ B 3]
    exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hB)
  have h2 : 2 * B ^ 2 ≤ B ^ 3 := by
    rw [pow_succ B 2]
    exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hB)
  have h1 : 2 * B ≤ B ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hB
  omega

private theorem w353570 {G : ℕ → ℕ} (hG : w767388 G) (b c : ℕ)
    (hc : c ≤ 12 * (b + 2) ^ 3 + 4 * (b + 2) ^ 2 + 8 * (b + 2) + 1) : c ≤ G^[2] b :=
  (w140807 (by omega) c hc).trans ((w545739 b).trans (w206277 hG b))

theorem w409695 {G G' : ℕ → ℕ} (hGG' : Lift G G') (d N n k a a' κ E : ℕ) :
    d * (E + E * N + κ * a') ≤ G' (d + N + n + k + a + a' + κ + E) := by
  set S := d + N + n + k + a + a' + κ + E
  refine (w353570 hGG'.1 S _ ?_).trans
    ((w496146 hGG'.1 (by norm_num : 2 ≤ 99) S).trans (hGG'.2 S))
  have hd : d ≤ S + 2 := by omega
  have hN : N ≤ S + 2 := by omega
  have hκ : κ ≤ S + 2 := by omega
  have ha' : a' ≤ S + 2 := by omega
  have hE : E ≤ S + 2 := by omega
  calc d * (E + E * N + κ * a')
      ≤ (S + 2) * ((S + 2) + (S + 2) * (S + 2) + (S + 2) * (S + 2)) := by gcongr
    _ ≤ 12 * (S + 2) ^ 3 + 4 * (S + 2) ^ 2 + 8 * (S + 2) + 1 := by ring_nf; omega

theorem w289940 {G G' : ℕ → ℕ} (hGG' : Lift G G') (d N n k a a' κ E s w040448 : ℕ)
    (w352744 : w040448 ≤ G (d + a' + (d * (E + E * N) + κ + 1) + s)) :
    1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) + w040448 ≤ G' (d + N + n + k + a + a' + κ + E + s) := by
  obtain ⟨hG, hlift⟩ := hGG'
  set S := d + N + n + k + a + a' + κ + E
  set T := S + s
  have hd : d ≤ S + 2 := by omega
  have hN : N ≤ S + 2 := by omega
  have hk : k ≤ S + 2 := by omega
  have ha : a ≤ S + 2 := by omega
  have ha' : a' ≤ S + 2 := by omega
  have hκ : κ ≤ S + 2 := by omega
  have hE : E ≤ S + 2 := by omega
  have hx : d + a' + (d * (E + E * N) + κ + 1) + s ≤ G^[2] T := by
    refine w353570 hG T _ ?_
    have hd' : d ≤ T + 2 := by omega
    have hN' : N ≤ T + 2 := by omega
    have w745764 : E ≤ T + 2 := by omega
    calc d + a' + (d * (E + E * N) + κ + 1) + s
        ≤ (T + 2) + (T + 2) + ((T + 2) * ((T + 2) + (T + 2) * (T + 2)) + (T + 2) + 1) +
          (T + 2) := by gcongr <;> omega
      _ ≤ 12 * (T + 2) ^ 3 + 4 * (T + 2) ^ 2 + 8 * (T + 2) + 1 := by ring_nf; omega
  have w026999 : w040448 ≤ G^[3] T := by
    rw [Function.iterate_succ_apply']
    exact w352744.trans (hG.1 hx)
  have w220781 : 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) ≤ G^[3] T := by
    refine (w353570 hG S _ ?_).trans (((hG.1.iterate 2) (by omega : S ≤ T)).trans
      (w496146 hG (by norm_num) T))
    calc 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
          d * (k + (E * N + κ * a' + k) + E)
        ≤ 1 + (S + 2) * ((S + 2) + (S + 2)) + (2 * (S + 2) * ((S + 2) + 1) + (S + 2) + (S + 2) +
          (S + 2) + (S + 2) * ((S + 2) + (S + 2) + 1)) + (S + 2) * ((S + 2) +
          ((S + 2) * (S + 2) + (S + 2) * (S + 2) + (S + 2)) + (S + 2)) := by gcongr
      _ ≤ 12 * (S + 2) ^ 3 + 4 * (S + 2) ^ 2 + 8 * (S + 2) + 1 := by ring_nf; omega
  have h4 : G^[3] T + G^[3] T ≤ G^[4] T := by
    rw [Function.iterate_succ_apply' G 3]
    linarith [w028071 hG (G^[3] T)]
  exact (by omega : _ ≤ G^[4] T).trans ((w496146 hG (by norm_num : 4 ≤ 99) T).trans
    (hlift T))

end w439130.V.w618655.v477383
