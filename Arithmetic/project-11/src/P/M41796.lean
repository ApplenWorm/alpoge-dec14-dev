import P.M89320
import P.M83430

noncomputable section
namespace w403962.w820376.w057328
open w439130 w357961 w357961.w560388.w846893 MvPolynomial NumberField Module
open w439130.v896959 (w168457 w627752)
open Fintype (card)

private theorem w523397 {y i j x z : ℕ} (hy : 2 ≤ y) (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x + z ≤ y ^ (max i j + 1) := by
  have h1 : y ^ i ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left i j)
  have h2 : y ^ j ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right i j)
  calc x + z ≤ y ^ max i j * 2 := by omega
    _ ≤ y ^ max i j * y := Nat.mul_le_mul_left _ hy
    _ = y ^ (max i j + 1) := (pow_succ y _).symm

private theorem w232543 {y x K : ℕ} (hy : 2 ≤ y) (N : ℕ) (hK : N + 3 ≤ K)
    (hx : x ≤ 8 * y ^ N) : x ≤ y ^ K := by
  have h : 2 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy 3
  calc x ≤ y ^ N * 2 ^ 3 := by omega
    _ ≤ y ^ N * y ^ 3 := Nat.mul_le_mul_left _ h
    _ = y ^ (N + 3) := (pow_add y N 3).symm
    _ ≤ y ^ K := Nat.pow_le_pow_right (by omega) hK

private theorem w851172 {y i j x z : ℕ} (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x * z ≤ y ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hz

private theorem w003604 {y i x : ℕ} (hx : x ≤ y ^ i) (c : ℕ) : x ^ c ≤ y ^ (i * c) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx c

private theorem w978972 {y : ℕ} (hy : 2 ≤ y) (x : ℕ) : x ≤ y ^ x :=
  (Nat.lt_pow_self (by omega)).le

private theorem w223104 {y i j x : ℕ} (hy : 1 ≤ y) (hx : x ≤ y ^ i) (h : i ≤ j) :
    x ≤ y ^ j :=
  hx.trans (Nat.pow_le_pow_right hy h)

private theorem w777690 {y : ℕ} (hy : 2 ≤ y) (m : ℕ) : m.factorial ≤ y ^ (m * m) :=
  (Nat.factorial_le_pow m).trans ((Nat.pow_le_pow_left (w978972 hy m) m).trans_eq
    (pow_mul y m m).symm)

private theorem w010388 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) {Z x c : ℕ}
    (hx : x ≤ (Z + 2) ^ c) (hc : c ≤ (a + 10) ^ 2) : x ≤ G Z :=
  hx.trans ((Nat.pow_le_pow_left (by omega) c).trans
    ((Nat.pow_le_pow_right (by omega) hc).trans (hG.2 Z)))

private theorem w079952 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (x : ℕ) : x < G x :=
  w010388 hG (x := x + 1) (c := 1) (by rw [pow_one]; omega) (Nat.one_le_pow _ _ (by omega))

set_option maxHeartbeats 400000 in
private theorem w988879 {a z d k b a' κ E m w915899 c₀ N₂ Gg w207723 w908322 W₀ w369169 T A S₀ M : ℕ}
    (hz : 100 ≤ z) (hd : d ≤ z) (hk : k ≤ z) (hb : b ≤ z) (ha' : a' ≤ z) (hκ : κ ≤ z) (hE : E ≤ z)
    (hm : m ≤ z) (w177481 : w915899 ≤ z) (hc₀ : c₀ ≤ z) (hN₂ : N₂ ≤ z) (w048693 : Gg ≤ z) (w312585 : w207723 ≤ z)
    (hGX : w908322 ≤ z) (w783065 : W₀ = κ * k + w915899 + 2) (w773064 : w369169 = Gg * (k + 1) + 2 * d)
    (hT : T = k + b * k + (d + 1 + E) * w369169 + 2 * W₀) (hA : A = c₀ * T + 1 + a' * W₀ + d * a' * W₀)
    (w209012 : S₀ = 4 * d * A * (4 * W₀ * d + 1) ^ a)
    (hM : M = (S₀ + d + 2) * w207723 + (k + 2 + T) + (S₀ + d + 2) + N₂ +
      (k + d * (2 * w369169 + W₀ + m * W₀ + 1) + m * m)) :
    4 + 1 + (w915899 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * w908322) + 3 ≤
      (z + 2) ^ (32 + 10 * a) := by
  have hy : 2 ≤ z + 2 := by omega
  have hy1 : 1 ≤ z + 2 := by omega
  have w809962 : ∀ x, x ≤ z + 2 → x ≤ (z + 2) ^ 1 := fun x h => by rw [pow_one]; exact h
  have up : ∀ {x i : ℕ}, x ≤ (z + 2) ^ i → ∀ j, i ≤ j → x ≤ (z + 2) ^ j :=
    fun h j hij => w223104 hy1 h hij
  have w441784 := w809962 d (by omega)
  have w881811 := w809962 k (by omega)
  have w551699 := w809962 (k + 1) (by omega)
  have hbz := w809962 b (by omega)
  have w766504 := w809962 a' (by omega)
  have w744714 := w809962 κ (by omega)
  have w081051 := w809962 E (by omega)
  have w917482 := w809962 m (by omega)
  have w543904 := w809962 w915899 (by omega)
  have w707959 := w809962 c₀ (by omega)
  have w990699 := w809962 N₂ (by omega)
  have w877647 := w809962 Gg (by omega)
  have w835514 := w809962 w207723 (by omega)
  have w559699 := w809962 w908322 (by omega)
  have w320510 := w809962 2 (by omega)
  have w531031 := w809962 4 (by omega)
  have w693565 := w809962 8 (by omega)
  have w200873 := w809962 1 (by omega)
  have hW : W₀ ≤ (z + 2) ^ 5 := by
    have h1 := up (w851172 w744714 w881811) 2 (by norm_num)
    have h2 := up w543904 2 (by norm_num)
    have h3 := up w320510 2 (by norm_num)
    exact w232543 hy 2 (by omega) (by rw [w783065]; linarith)
  have hP : w369169 ≤ (z + 2) ^ 5 := by
    have h1 := up (w851172 w877647 w551699) 2 (by norm_num)
    have h2 := up (w851172 w320510 w441784) 2 (by norm_num)
    exact w232543 hy 2 (by omega) (by rw [w773064]; linarith)
  have hD1 : d + 1 + E ≤ (z + 2) ^ 4 := w232543 hy 1 (by omega) (by linarith)
  have w414016 : T ≤ (z + 2) ^ 12 := by
    have h1 := up w881811 9 (by norm_num)
    have h2 := up (w851172 hbz w881811) 9 (by norm_num)
    have h3 := up (w851172 hD1 hP) 9 (by norm_num)
    have h4 := up (w851172 w320510 hW) 9 (by norm_num)
    exact w232543 hy 9 (by omega) (by rw [hT]; linarith)
  have w732227 : A ≤ (z + 2) ^ 16 := by
    have h1 := up (w851172 w707959 w414016) 13 (by norm_num)
    have h2 := up w200873 13 (by norm_num)
    have h3 := up (w851172 w766504 hW) 13 (by norm_num)
    have h4 := up (w851172 (w851172 w441784 w766504) hW) 13 (by norm_num)
    exact w232543 hy 13 (by omega) (by rw [hA]; linarith)
  have hV : 4 * W₀ * d + 1 ≤ (z + 2) ^ 10 := by
    have h1 := up (w851172 (w851172 w531031 hW) w441784) 7 (by norm_num)
    have h2 := up w200873 7 (by norm_num)
    exact w232543 hy 7 (by omega) (by linarith)
  have w230755 : S₀ ≤ (z + 2) ^ (18 + 10 * a) := by
    rw [w209012]
    exact up (w851172 (w851172 (w851172 w531031 w441784) w732227) (w003604 hV a))
      _ (by omega)
  have w906855 : S₀ + d + 2 ≤ (z + 2) ^ (21 + 10 * a) := by
    have h2 := up w441784 (18 + 10 * a) (by omega)
    have h3 := up w320510 (18 + 10 * a) (by omega)
    exact w232543 hy (18 + 10 * a) (by omega) (by linarith)
  have w941097 : k + 2 + T ≤ (z + 2) ^ 15 := by
    have h1 := up w881811 12 (by norm_num)
    have h2 := up w320510 12 (by norm_num)
    exact w232543 hy 12 (by omega) (by linarith)
  have w662376 : k + d * (2 * w369169 + W₀ + m * W₀ + 1) + m * m ≤ (z + 2) ^ 16 := by
    have w660186 : 2 * w369169 + W₀ + m * W₀ + 1 ≤ (z + 2) ^ 9 := by
      have h1 := up (w851172 w320510 hP) 6 (by norm_num)
      have h2 := up hW 6 (by norm_num)
      have h3 := up (w851172 w917482 hW) 6 (by norm_num)
      have h4 := up w200873 6 (by norm_num)
      exact w232543 hy 6 (by omega) (by linarith)
    have h1 := up (w851172 w441784 w660186) 13 (by norm_num)
    have h2 := up w881811 13 (by norm_num)
    have h3 := up (w851172 w917482 w917482) 13 (by norm_num)
    exact w232543 hy 13 (by omega) (by linarith)
  have w229801 : M ≤ (z + 2) ^ (25 + 10 * a) := by
    have h1 := up (w851172 w906855 w835514) (22 + 10 * a) (by omega)
    have h2 := up w941097 (22 + 10 * a) (by omega)
    have h3 := up w906855 (22 + 10 * a) (by omega)
    have h4 := up w990699 (22 + 10 * a) (by omega)
    have h5 := up w662376 (22 + 10 * a) (by omega)
    exact w232543 hy (22 + 10 * a) (by omega) (by rw [hM]; linarith)
  have hM3 : M + 3 ≤ (z + 2) ^ (28 + 10 * a) := by
    have h1 := up (w809962 3 (by omega)) (25 + 10 * a) (by omega)
    exact w232543 hy (25 + 10 * a) (by omega) (by linarith)
  have h1 := up (w851172 hM3 w559699) (29 + 10 * a) (by omega)
  have h2 := up w531031 (29 + 10 * a) (by omega)
  have h3 := up w200873 (29 + 10 * a) (by omega)
  have h4 := up (w809962 (w915899 + 1) (by omega)) (29 + 10 * a) (by omega)
  have h5 := up (w851172 (w851172 w693565 w081051) (w003604 w441784 2))
    (29 + 10 * a) (by omega)
  have w911673 := up (w809962 (N₂ + 1) (by omega)) (29 + 10 * a) (by omega)
  have h7 := up (w809962 3 (by omega)) (29 + 10 * a) (by omega)
  exact w232543 hy (29 + 10 * a) (by omega) (by linarith)

set_option maxHeartbeats 1000000 in
theorem w054273 : w544675 := by
  intro a G G' w424931 w846333 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d b a' κ E g Q
    r₁ w274796 hn hsize hden hnum hr₁
  classical
  have hF : w976274 a G := w424931.1
  have hlt : ∀ x, x < G x := w079952 hF
  have hmono : Monotone G := hF.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with w125413
  have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hr : 1 ≤ ((Q + 1 : ℕ) : ℝ) * r := by
    push_cast
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [w125413, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Q + 1) : (0 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ))
    linarith
  let _ : Fintype (w003258.w067918.w209972 σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (w003258.w067918.w209972 σ κ) with hm
  have w542088 : m ≤ (κ + 1) ^ Fintype.card σ := w003258.w067918.w657742 σ κ
  set c₀ := (algebra d g n k b a' κ E hn).choose with hc₀
  have w563920 : c₀ ≤ G (d + g + n + k + b + a' + κ + E) :=
    (algebra d g n k b a' κ E hn).choose_spec.1
  set w915899 : ℕ := G (d + m) with w177481
  have w579527 : (short d (w003258.w067918.w209972 σ κ)).choose ≤ w915899 :=
    (short d (w003258.w067918.w209972 σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + w915899 + 2 with w783065
  set w369169 : ℕ := G g * (k + 1) + 2 * d with w773064
  set T : ℕ := k + b * k + (d + 1 + E) * w369169 + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j with hΓ
  have w945697 : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    w003258.w067918.w820749 A W₀ d (Q + 1) hr
  set w135599 : ℕ := ∑ j ∈ Finset.range d, Γ j with w031514
  set K₁ : ℕ := k + d * (2 * w369169 + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + b + a' + κ + E + w135599) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + w135599 + N₂ + K₁ with hk'
  have w660213 : 0 < k' := by omega
  set ρ' := (wide d (w487073.v801307.w195809 α β (w003258.w067918.w209972 σ κ))
    (β ⊕ Bool ⊕ (w003258.w067918.w209972 σ κ) ×
        (w003258.w067918.w209972 σ κ)) n (d + 1) k' hn w660213).choose with w694965
  have w846097 := (wide d (w487073.v801307.w195809 α β (w003258.w067918.w209972 σ
      κ))
    (β ⊕ Bool ⊕ (w003258.w067918.w209972 σ κ) ×
        (w003258.w067918.w209972 σ κ)) n (d + 1) k' hn w660213).choose_spec.1
  set X : ℕ := d + Fintype.card (w487073.v801307.w195809 α β
      (w003258.w067918.w209972 σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (w003258.w067918.w209972 σ κ) ×
        (w003258.w067918.w209972 σ κ)) + n +
    (d + 1) with hX
  set R : ℕ := 4 * (Q + 1) * (w915899 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * (k' + 2) ^ G X with hR
  have w889387 : R ≤ (Q + 2) ^ G' g := by
    have hsq : 20 * a + 100 ≤ (a + 10) ^ 2 := by nlinarith only [Nat.zero_le (a * a)]
    have w658205 : ∀ c, c ≤ 20 * a + 100 → c ≤ (a + 10) ^ 2 := fun c hc => hc.trans hsq
    have hda : d ≤ a := by omega
    have w634888 : Fintype.card σ ≤ a := by omega
    have w254759 : g ≤ G g := (hlt g).le
    have h12 : G g ≤ G (G g) := (hlt _).le
    have h23 : G (G g) ≤ G (G (G g)) := (hlt _).le
    have w575453 : m ≤ (g + 2) ^ a := w542088.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) w634888))
    have hm1 : m ≤ G g := w010388 hF w575453 (w658205 _ (by omega))
    have hdm : d + m ≤ G g :=
      w010388 hF (w523397 (by omega) (hda.trans (w978972 (by omega) a)) w575453)
        (w658205 _ (by omega))
    have hy0 : d + g + n + k + b + a' + κ + E ≤ G g :=
      w010388 hF (c := 2) (by nlinarith only [hsize, Nat.zero_le (g * g)]) (w658205 _ (by omega))
    have w514142 : w915899 ≤ G (G g) := hmono hdm
    have w746264 : c₀ ≤ G (G g) := w563920.trans (hmono hy0)
    have w312585 : G (d + g + n + k + b + a' + κ + E) ≤ G (G g) := hmono hy0
    have w779656 : N₂ ≤ G (G g) :=
      hmono (w010388 hF (c := 1) (by rw [pow_one]; omega) (w658205 _ (by omega)))
    have hX2 : X ≤ G (G g) := by
      refine w010388 hF (Z := G g) (c := 3) ?_ (w658205 _ (by omega))
      rw [hX]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← hm]
      have hmm := Nat.mul_le_mul hm1 hm1
      have hca : Fintype.card α ≤ G g := by omega
      have hcb : Fintype.card β ≤ G g := by omega
      have w375690 : d ≤ G g := by omega
      have hng : n ≤ G g := by omega
      nlinarith only [hmm, hm1, hca, hcb, w375690, hng]
    have hGX : G X ≤ G (G (G g)) := hmono hX2
    set z := G (G (G g)) with hz
    have w693202 : 100 ≤ z := w010388 hF (Z := G (G g)) (c := 7)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ G (G g) + 2) 7))
      (w658205 _ (by omega))
    obtain ⟨S₀, w209012⟩ : ∃ S, S = 4 * d * A * (4 * W₀ * d + 1) ^ a := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E) + (k + 2 + T) +
        (S₀ + d + 2) + N₂ + (k + d * (2 * w369169 + W₀ + m * W₀ + 1) + m * m) := ⟨_, rfl⟩
    obtain ⟨e₃, w567686⟩ : ∃ e, e = 4 + 1 + (w915899 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * G X) :=
      ⟨_, rfl⟩
    have w349862 : e₃ + 3 ≤ (z + 2) ^ (32 + 10 * a) := by
      rw [w567686]
      exact w988879 w693202 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGX w783065 w773064 hT hA w209012 hM
    have w571671 : G z ≤ G' g :=
      (Function.monotone_iterate_of_id_le (fun x => (hlt x).le) (by norm_num : 4 ≤ 9) g).trans
        (w424931.2 g)
    have hfin : e₃ + 3 ≤ G' g := (w010388 hF w349862 (w658205 _ (by omega))).trans w571671
    have hB : 2 ≤ Q + 2 := by omega
    have hB1 : 1 ≤ Q + 2 := by omega
    have w290141 : Q + 1 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
    have w031514 : w135599 ≤ S₀ * (Q + 1) ^ (d + 1) := by
      have w377871 : ∀ j < d, Γ j ≤ 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by
        intro j hj
        have hx : 4 * W₀ * d * (Q + 1) + 1 ≤ (4 * W₀ * d + 1) * (Q + 1) := by
          rw [add_mul, one_mul]
          exact Nat.add_le_add_left (by omega) _
        have h1 : (4 * W₀ * d * (Q + 1) + 1) ^ j ≤ ((4 * W₀ * d + 1) * (Q + 1)) ^ d :=
          (Nat.pow_le_pow_left hx j).trans (Nat.pow_le_pow_right (by positivity) hj.le)
        have h2 : ((4 * W₀ * d + 1) * (Q + 1)) ^ d ≤ (4 * W₀ * d + 1) ^ a * (Q + 1) ^ d := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hda)
        calc Γ j = 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j := rfl
          _ ≤ 4 * A * (Q + 1) * ((4 * W₀ * d + 1) ^ a * (Q + 1) ^ d) :=
            Nat.mul_le_mul_left _ (h1.trans h2)
          _ = 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by ring
      calc w135599 ≤ ∑ j ∈ Finset.range d, 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) :=
            Finset.sum_le_sum fun j hj => w377871 j (Finset.mem_range.mp hj)
        _ = S₀ * (Q + 1) ^ (d + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, w209012]
            ring
    have he₁ : w135599 + 2 ≤ (Q + 2) ^ (S₀ + d + 2) := by
      have h1 := w031514.trans (w851172 (w978972 hB S₀) (w003604 w290141 (d + 1)))
      have h2 : 2 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
      exact w223104 hB1 (w523397 hB h1 h2) (by omega)
    have hk₀ : k₀ ≤ (Q + 2) ^ ((S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E)) := by
      rw [pow_mul]
      exact (w846333 (d + g + n + k + b + a' + κ + E) w135599).trans (Nat.pow_le_pow_left he₁ _)
    have hK : K₁ ≤ (Q + 2) ^ (k + d * (2 * w369169 + W₀ + m * W₀ + 1) + m * m) := by
      have hf : 1 ≤ m.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h1 : K₁ ≤ (k + d * (2 * w369169 + W₀ + m * W₀ + 1)) * m.factorial := by
        have h2 := Nat.mul_le_mul_left k hf
        have h3 := Nat.mul_le_mul_left (d * (2 * w369169 + W₀ + m * W₀)) hf
        rw [hK₁]
        nlinarith only [h2, h3]
      exact h1.trans (w851172 (w978972 hB _) (w777690 hB m))
    have w321416 : k' + 2 ≤ (Q + 2) ^ (M + 3) := by
      have hM2 : S₀ + d + 2 ≤ M := by rw [hM]; omega
      have h1 := w223104 (j := M) hB1 hk₀ (by rw [hM]; omega)
      have h2 := w223104 (j := M) hB1 (w978972 hB (k + 2 + T)) (by rw [hM]; omega)
      have h3 := w223104 hB1 he₁ hM2
      have h4 := w223104 (j := M) hB1 (w978972 hB N₂) (by rw [hM]; omega)
      have h5 := w223104 (j := M) hB1 hK (by rw [hM]; omega)
      have w911673 := w223104 (j := M) hB1 (show 2 ≤ (Q + 2) ^ 1 by rw [pow_one]; omega) (by omega)
      exact w232543 hB M le_rfl (by rw [hk']; linarith only [h1, h2, h3, h4, h5, w911673])
    have w544230 : R ≤ (Q + 2) ^ (e₃ + 3) := by
      have h1 := w223104 (j := e₃) hB1 (w851172 (w851172 (w978972 hB 4) w290141)
        (w978972 hB (w915899 + 1))) (by rw [w567686]; omega)
      have h2 := w223104 (j := e₃) hB1 (w978972 hB (8 * E * d ^ 2 + 1))
        (by rw [w567686]; omega)
      have h3 := w223104 (j := e₃) hB1 (w851172 (w978972 hB (N₂ + 1))
        (w003604 w321416 (G X))) (by rw [w567686]; omega)
      exact w232543 hB e₃ le_rfl ((Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans
        (by linarith only [Nat.zero_le ((Q + 2) ^ e₃)]))
    exact w544230.trans (Nat.pow_le_pow_right hB1 hfin)
  have w607982 : 0 < R := by rw [hR]; positivity
  have w157310 : (0 : ℝ) < R := Nat.cast_pos.mpr w607982
  have w181890 : (R : ℝ) = 4 * (Q + 1) * (w915899 + 1) + (8 * E * d ^ 2 + 1) +
      (N₂ + 1) * ((k' : ℝ) + 2) ^ G X := by
    rw [hR]
    push_cast
    ring
  have w697104 : (0 : ℝ) ≤ (k' : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) k'; linarith
  have w953708 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le w846097) (pow_nonneg w697104 _)
  set ρ : ℝ := 1 / R with hρ
  have w401770 : 0 < ρ := by rw [hρ]; exact one_div_pos.mpr w157310
  have hR₁ : (0 : ℝ) ≤ 4 * (Q + 1) * (w915899 + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have w791105 : (0 : ℝ) ≤ (N₂ + 1) * ((k' : ℝ) + 2) ^ G X :=
    mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) N₂; linarith) (pow_nonneg w697104 _)
  have w653026 : ρ ≤ 1 := by
    rw [hρ, div_le_one w157310, w181890]
    linarith
  have w749410 : ρ ≤ r / (4 * (w915899 + 1)) := by
    rw [hρ, div_le_div_iff₀ w157310 (by positivity), one_mul]
    have w840424 : (4 * (Q + 1) * (w915899 + 1) : ℝ) ≤ R := by rw [w181890]; linarith
    have h1 : r * (4 * (Q + 1) * (w915899 + 1)) ≤ r * R := mul_le_mul_of_nonneg_left w840424 hr0.le
    have h2 : (1 : ℝ) ≤ (Q + 1) * r := by exact_mod_cast hr
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (w915899 + 1))
    linarith
  have w499485 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [w181890]
    linarith
  have w821099 : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ w157310 (by positivity), one_mul]
    have h1 : ((N₂ + 1) * ((k' : ℝ) + 2) ^ G X : ℝ) ≤ R := by rw [w181890]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 w953708.le
    have h3 := mul_le_mul_of_nonneg_left w846097 (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, w554575 w487073.v801307.w396418 hlt wide algebra
    short bound den num e u hn hg1 (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) w579527
    w783065 w773064 hT hA w945697 hK₁ le_rfl w660213 w401770 w653026 w749410 w499485 w821099⟩
  rw [hρ, mul_one_div, le_div_iff₀ w157310, one_mul]
  exact_mod_cast w889387

end w403962.w820376.w057328
