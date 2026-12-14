module
public import P.M51105

@[expose] public section

namespace w439130.V.w618655
variable {G G' : ℕ → ℕ}

namespace w767388

theorem w188650 (h : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem v269580 (h : w767388 G) (b : ℕ) : b < G b := by have := h.w188650 b; omega

theorem w877084 (h : w767388 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.v269580 (G^[i] b); omega

theorem w016201 (h : w767388 G) (i b : ℕ) : b ≤ G^[i] b := le_trans (Nat.le_add_right _ _) (h.w877084 i b)

theorem w324033 (h : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.w016201 k b'))

theorem up (h : w767388 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b := hx.trans (h.w324033 hij le_rfl)

theorem w738684 (h : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem v049081 (h : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  h.w738684 (by omega) (by omega)

theorem w089393 (h : w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : 2 ^ x ≤ G^[i + 1] b :=
  h.w738684 (by omega) (by omega)

theorem v904578 (h : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (h.w738684 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem v707039 (h : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (h.w738684 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem v435866 (h : w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.v049081 hx hx)

theorem v073861 (h : w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem w907279 (h : w767388 G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.w324033 le_rfl hx

theorem w397981 (h : w767388 G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num) (h.w738684 (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.w738684 (i := 1) (b := b) (x := 6) (y := 6) (by omega) (by omega))

theorem w001703 (h : w767388 G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.v049081 (le_trans (by norm_num) (h.w397981 b)) (le_trans (by norm_num) (h.w397981 b))

theorem iterate (h : w767388 G) {i : ℕ} (hi : 0 < i) : w767388 G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.w324033 (i := 1) hi le_rfl)⟩

theorem w519721 (h : w767388 G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ w126701 G b := h.w324033 hn le_rfl

theorem w111181 (h : w767388 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ w126701 G b :=
  h.w519721 (h.up (h.v049081 (le_trans (by norm_num) (h.w397981 b))
    (le_trans (by omega) (h.w397981 b))) (by norm_num))

theorem w464388 (h : w767388 G) (b : ℕ) : G b ≤ w126701 G b := h.w111181 (i := 0) (by norm_num) b

theorem w126701 (h : w767388 G) : w767388 (w126701 G) :=
  ⟨fun _ _ hb => h.w324033 (h.w324033 le_rfl hb) hb, fun b => (h.2 b).trans (h.w464388 b)⟩

theorem w812168 (h : w767388 G) (i : ℕ) : w767388 (w618655.w126701^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.w126701

theorem w375972 (h : w767388 G) (i j b : ℕ) : w618655.w126701^[i] G b ≤ w618655.w126701^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.w812168 _).w464388 b)

theorem w598163 (h : w767388 G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_succ_self).trans (h.w907279 k (ih fun j hj => hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem w230601 (h : w767388 G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b) (h₀ : x 0 ≤ G^[99] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) : G^[99] (x n) ≤ w618655.w126701 G b := by
  refine (h.w907279 99 (h.w598163 99 h₀ hx)).trans (h.w519721 ?_)
  have h₁ : n + 2 ≤ G^[98] b := h.v707039 hn (h.up (le_trans (by norm_num) (h.w397981 b)) (by norm_num))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.v904578 (h.up (le_trans (by norm_num) (h.w397981 b)) (by norm_num)) h₁
  omega

theorem w059522 (h : w767388 G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) : Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b => by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem w991492 (h : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.w324033 (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end w767388

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b := (h.1.up hx hi).trans (h.2 b)

theorem v383889.lift {i : ℕ} (h : v383889 (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.w111181 (i := 1) (by norm_num) b).trans
    ((h.1.w375972 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

theorem w174552 : w648276 := fun _ h =>
  ⟨h.v269580, fun i => h.iterate i.succ_pos, h.w126701, fun _ _ _ _ => h.w324033, fun _ _ _ _ hx hy =>
    ⟨h.v707039 hx hy, h.v904578 hx hy, h.v049081 hx hy, h.w089393 hx, h.v435866 hx, h.v073861 hx⟩, h.w001703,
    fun _ _ _ => h.w230601, fun i _ hij => h.w059522 i (h.w991492 hij), fun _ hi => h.w111181 hi,
    fun i j => ⟨h, h.w375972 i j⟩, fun _ _ hj => ⟨hj.lift, h.w126701, hj.2⟩⟩

end w439130.V.w618655
