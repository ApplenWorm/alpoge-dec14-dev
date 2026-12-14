import P.M84734
import P.M66711
import P.M15912
import P.M83763

set_option autoImplicit false
noncomputable section
namespace w228282.w642562.K
open Matrix Complex w810138
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w590911)
variable {g r M : ℕ}

@[simp] theorem w869436 (η : v574918 g) (i : Fin g) : v504839 (r := r) η (.inl (Fin.castAdd r i)) = η (.inl i) := by simp [v504839, w694113]
@[simp] theorem w365661 (η : v574918 g) (i : Fin g) : v504839 (r := r) η (.inr (Fin.castAdd r i)) = η (.inr i) := by simp [v504839, w694113]
@[simp] theorem w545108 (η : v574918 g) (i : Fin r) : v504839 η (.inl (Fin.natAdd g i)) = 0 := by simp [v504839, w694113]
@[simp] theorem w944026 (η : v574918 g) (i : Fin r) : v504839 η (.inr (Fin.natAdd g i)) = 0 := by simp [v504839, w694113]
theorem w973794 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun e => by
  have := congrArg Fin.val e
  simp at this; omega
theorem w220369 {α : Type} {a b : w613553 (g + r) → α} (h1 : ∀ i, a (.inl (Fin.castAdd r i)) = b (.inl (Fin.castAdd r i)))
    (h2 : ∀ i, a (.inr (Fin.castAdd r i)) = b (.inr (Fin.castAdd r i)))
    (h3 : ∀ i, a (.inl (Fin.natAdd g i)) = b (.inl (Fin.natAdd g i)))
    (h4 : ∀ i, a (.inr (Fin.natAdd g i)) = b (.inr (Fin.natAdd g i))) : a = b :=
  funext fun i => match i with
    | .inl i => Fin.addCases (motive := fun i => a (.inl i) = b (.inl i)) h1 h3 i
    | .inr i => Fin.addCases (motive := fun i => a (.inr i) = b (.inr i)) h2 h4 i
def w470064 (r : ℕ) : v574918 g →ₗ[ℤ] v574918 (g + r) where
  toFun := v504839
  map_add' a b := w220369 (by simp) (by simp) (by simp) (by simp)
  map_smul' k a := w220369 (by simp) (by simp) (by simp) (by simp)
theorem w846032 (a b : v574918 g) : v504839 (r := r) (a + b) = v504839 a + v504839 b := (w470064 r).map_add a b
theorem w099160 (k : ℤ) (a : v574918 g) : v504839 (r := r) (k • a) = k • v504839 a := (w470064 r).map_smul k a
def up (m : Fin r → ℤ) : v574918 (g + r) := Sum.elim 0 (Fin.addCases 0 m)
def v780494 (a : v574918 (g + r)) : v574918 g := a ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem w546601 (a : v574918 (g + r)) : a = up (fun j => a (.inr (Fin.natAdd g j))) + v504839 (v780494 a) +
    ∑ j, a (.inl (Fin.natAdd g j)) • low ℤ g j :=
  w220369 (by simp [up, v780494, low, Pi.single_apply, w973794]) (by simp [up, v780494, low]) (by simp [up, low, Pi.single_apply])
    (by simp [up, low])
theorem w794261 (m : Fin r → ℤ) : up (g := g) m = ∑ j, m j • up (Pi.single j 1) :=
  w220369 (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, Pi.single_apply])
def w454046 (o : w570889 r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem w272772 (hM : 0 < M) {L : ℕ} (hL : 0 < L) (c₀ : w529675 g M) (T : w300491 (g + r)) (o : w570889 r) (c : w529675 g M) :
    w204465 (M * L) c₀ T ((-(4 * (M * L)) : ℤ) • up (w454046 o) + (4 * L : ℤ) • v504839 fun i => ((c i : ℕ) : ℤ)) =
      F.v343061 (w228282.co M) (none, c₀) T (o, c) := by
  have : (M : ℚ) ≠ 0 := by positivity
  have : (L : ℚ) ≠ 0 := by positivity
  rw [w204465, F.v343061, w228282.co.eq_1 M T (o, c)]
  congr 2
  refine w220369 (fun i => ?_) (fun i => ?_) (fun i => by simp [up]) fun i => ?_
  · simp [up]; field_simp
  · simp [up]; field_simp
  · cases o with
    | none => simp [up, w454046]
    | some p =>
      simp only [up, w454046, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, Fin.addCases_right, w944026, Option.elim_some]
      split_ifs
      · simp; field_simp
      · simp
theorem w202543 {q : ℕ} (hq : 0 < q) (L : ℕ) (c₀ : w529675 g M) (T : w300491 (g + r)) (a : v574918 (g + r)) :
    w204465 (q * L) c₀ T ((q : ℤ) • a) = w204465 L c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [w204465, w204465]; congr 2; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]

theorem w351303 {F : Type} [Field F] {h : ℤ} {ζ : ℤ → F} {u : v574918 (g + r) → F} (S : w322632 h ζ u) {c : F} (c0 : c ≠ 0) :
    w322632 h ζ fun a => c * u a :=
  ⟨w557246.w457717 S.pure c, fun a => by rw [S.even], fun a n => by rw [S.w443008, mul_left_comm],
    fun a j => by rw [S.low, mul_left_comm], fun a b d e y hy => by
      have := congrArg (c ^ 4 * ·) (S.w404077 a b d e y hy)
      simp only [Finset.mul_sum] at this
      refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun i _ => by ring)),
    fun a => (S.nz a).imp fun _ he => mul_ne_zero c0 he⟩

theorem w175446 (w419095 : w055004) {L : ℕ} (hL : 0 < L) (c₀ : w529675 g M) {T : w300491 (g + r)} (hT : T ∈ w982834 g r)
    (n0 : w228282.co M T (none, c₀) ≠ 0) : w322632 (2 * (L : ℤ)) (w977481 (2 * L)) (w204465 L c₀ T) := by
  have S := w419095 g r (2 * L) (by omega) T hT
  have e : w204465 L c₀ T = fun a => (w228282.co M T (none, c₀))⁻¹ * v956908 T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    funext a; rw [w204465, div_eq_inv_mul]; congr 2; funext i; push_cast; ring
  rw [e]
  exact w351303 S (inv_ne_zero n0)

section
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : v574918 (g + r) → F}
theorem w362706 (S : w322632 h ζ u) (j : Fin r) (k : ℤ) (a : v574918 (g + r)) :
    u (a + k • low ℤ g j) = ζ (k * v657442 (low ℤ g j) a) * u a := by
  have nat : ∀ (n : ℕ) a, u (a + (n : ℤ) • low ℤ g j) = ζ (n * v657442 (low ℤ g j) a) * u a := fun n a => by
    induction n with
    | zero => simp [S.pure.z0]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, S.low, ih, ← mul_assoc, ← S.pure.w647501]
      congr 2; rw [w557246.w142327, w557246.w732171, w557246.w940453]; ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact nat n a
  · have := nat n (a + -(n : ℤ) • low ℤ g j)
    rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at this
    rw [this, ← mul_assoc, ← S.pure.w647501, w557246.w142327, w557246.w732171, w557246.w940453, mul_zero, add_zero, neg_mul,
      neg_add_cancel, S.pure.z0, one_mul]
theorem w489325 (S : w322632 h ζ u) (d : ℤ) (k : Fin r → ℤ) (a : v574918 (g + r)) :
    ∃ n, u (a + ∑ j, (d * k j) • low ℤ g j) = ζ (d * n) * u a := by
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => exact ⟨0, by simp [S.pure.z0]⟩
  | insert j s hj ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨_, by rw [Finset.sum_insert hj, add_comm (_ • _), ← add_assoc, w362706 S, hn, ← mul_assoc, ← S.pure.w647501,
      mul_assoc d, ← mul_add]⟩
end

theorem v536558 (w419095 : w055004) (tr : w975152) : ∃ e : ℕ, ∀ g r M (c₀ : w529675 g M), 4 ∣ M → 0 < M → ∀ T ∈ w982834 g r,
    w228282.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, w204465 (M * L) c₀ T a ∈ A) →
    (∀ k, w977481 (2 * (M * L)) k ∈ A ∧ ν (w977481 (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (w613553 g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : v574918 (g + r), ∃ m : v574918 g, ν (w204465 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • v504839 m)) ≠ 0) →
    (∀ c, ν (F.v343061 (w228282.co M) (none, c₀) T c) ≤ B) →
    (∃ U, w161086 U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.v343061 (w228282.co M) (none, c₀) T c)) → ∀ (a : v574918 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (w204465 (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : v574918 g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (w204465 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • v504839 m)) := by
  obtain ⟨e, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), ?_⟩
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB w871664 w470140 mul w881442 nz w974735 ⟨U, ⟨⟨U₀, w383021, w851666⟩, w732818⟩, lo⟩ a n hn
  have w702372 : 0 < M * L := Nat.mul_pos hM hL
  have S := w175446 w419095 w702372 c₀ hT n0
  have co := w272772 hM hL c₀ T
  generalize w204465 (M * L) c₀ T = u at *
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (M * L : ℕ) := ⟨_, rfl⟩
  have hl' : (M : ℤ) * L = l := by rw [hl]; push_cast; rfl
  have w040100 : l = 4 * L * q := by rw [← hl', hq]; push_cast; ring
  rw [← hl] at S nz ⊢
  rw [hl'] at co hn
  let φ : v574918 (g + r) → Γ := fun a => ν (u a)
  have w622489 : ∀ {a b k}, u a = w977481 (2 * (M * L)) k * u b → φ a = φ b := fun {a b k} h => by
    simp only [φ]; rw [h, mul _ (w470140 k).1 _ (w871664 b), (w470140 k).2, one_mul]
  have red : ∀ (a : v574918 (g + r)) (m : v574918 g), ∃ c : w613553 g → Fin 4, φ (a + l • v504839 m) = φ (a + l • v504839 fun i => ((c i : ℕ) : ℤ)) := fun a m => by
    have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i = (c : ℕ) + 4 * k := fun i =>
      ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by simp only; omega⟩
    choose c k h using this
    refine ⟨c, Eq.trans (congrArg φ ?_) (w622489 (S.w443008 _ k))⟩
    rw [show m = (fun i => ((c i : ℕ) : ℤ)) + (4 : ℤ) • k from funext h, w846032, w099160]; module
  choose cm w672386 using fun a : v574918 (g + r) => Finite.exists_max fun c : w613553 g → Fin 4 => φ (a + l • v504839 fun i => ((c i : ℕ) : ℤ))
  let ψ : v574918 (g + r) → Γ := fun a => φ (a + l • v504839 fun i => ((cm a i : ℕ) : ℤ))
  have le : ∀ (a : v574918 (g + r)) (m : v574918 g), φ (a + l • v504839 m) ≤ ψ a := fun a m => by obtain ⟨c, h⟩ := red a m; exact h.trans_le (w672386 a c)
  have w692547 : ∀ a, φ a ≤ ψ a := fun a => by simpa [show v504839 (r := r) (0 : v574918 g) = 0 from (w470064 r).map_zero] using le a 0
  have pB : ∀ o, ψ ((-(4 * l)) • up (w454046 o)) ≤ B := fun o => by
    have q0 : 0 < q := by omega
    have := w974735 (o, fun i => ⟨q * cm ((-(4 * l)) • up (w454046 o)) i, by
      exact (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) q0).trans_eq (by omega)⟩)
    rw [← co] at this
    refine le_of_eq_of_le (congrArg φ ?_) this
    congr 1
    conv_lhs => rw [w040100, mul_smul, ← w099160, ← w040100]
    rfl
  have w579066 : (-(4 * l)) • up (g := g) (w454046 (none : w570889 r)) = 0 :=
    w220369 (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, w454046])
  obtain ⟨-, t2, w823203, w748634⟩ := tr _ _ Γ (l • w470064 r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have w258653 : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (w871664 a) (w871664 b)) (w871664 c)) (w871664 d), by
          rw [mul _ (mul_mem (mul_mem (w871664 a) (w871664 b)) (w871664 c)) _ (w871664 d), mul _ (mul_mem (w871664 a) (w871664 b)) _ (w871664 c),
            mul _ (w871664 a) _ (w871664 b)]⟩
      obtain ⟨i, hi⟩ := w881442 _ (w258653 a b c d).1 _ (fun i => mul_mem (w470140 _).1 (w258653 _ _ _ _).1) (S.w404077 a b c d y h)
      rw [(w258653 _ _ _ _).2, mul _ (w470140 _).1 _ (w258653 _ _ _ _).1, (w470140 _).2, one_mul, (w258653 _ _ _ _).2, mul_smul] at hi
      exact ⟨v229546 i, hi⟩, le, fun a => ⟨_, rfl⟩, w579066 ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := w383021.2 m
      choose k hk using h
      have := lo _ (w851666 c hc)
      rw [← co, w579066, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • v504839 _
      rw [← w099160, ← w099160, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have w617143 : 1 ≤ K * B := one_le_mul hK hB
  have w066048 : ∀ o, ψ ((-(4 * l)) • up (w454046 o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (w454046 o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ w617143)), by
      obtain ⟨c, hc⟩ := w732818 o
      have := lo _ hc
      rw [← co] at this
      rw [mul_assoc]
      refine this.trans (mul_le_mul' le_rfl ((w692547 _).trans (t2 _ _ M hM ⟨(4 : ℤ) • fun i => ((c i : ℕ) : ℤ), ?_⟩)))
      change l • v504839 _ = _
      rw [w099160, ← hl']; module⟩
  have e1 : ∀ i : Fin r, w454046 (some ⟨(i, i), le_rfl⟩) = Pi.single i 1 := fun i => by
    funext j; simp [w454046, Pi.single_apply]
  have e2 : ∀ (i i' : Fin r) (h : i < i'), (-(4 * l)) • up (g := g) (w454046 (some ⟨(i, i'), h.le⟩)) =
      (-(4 * l)) • up (Pi.single i 1) + (-(4 * l)) • up (Pi.single i' 1) := fun i i' h => by
    rw [← smul_add]; congr 1
    refine w220369 (by simp [up]) (by simp [up]) (by simp [up]) fun j => ?_
    by_cases a1 : j = i
    · simp [up, w454046, a1, h.ne]
    · simp [up, w454046, a1, Pi.single_apply]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (M * L) := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 4 * l := by rw [hN, hl]; push_cast; rfl
  obtain ⟨s1, s2⟩ := w748634 r (fun i => (-(4 * l)) • up (Pi.single i 1)) (B * (K * B) ^ e)
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ w617143)) (fun i => e1 i ▸ w066048 _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ w066048 _
      · rw [add_comm]; exact e2 i' i h ▸ w066048 _) (by simpa [hN'] using hn)
  have w188036 : ∑ j, -a (.inr (Fin.natAdd g j)) • (-(4 * l)) • up (g := g) (Pi.single j 1) =
      (4 * l) • up fun j => a (.inr (Fin.natAdd g j)) := by
    rw [w794261 fun j => a _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [w188036] at s1 s2
  have sh : ∀ m : v574918 g, φ (N • a + l • v504839 m) = φ (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • v504839 m) := fun m => by
    obtain ⟨k, hk⟩ := w489325 S (4 * l) (fun j => a (.inl (Fin.natAdd g j)))
      (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • v504839 m + (2 * (2 * l)) • v504839 (v780494 a))
    refine Eq.trans (congrArg φ ?_) ((w622489 hk).trans (w622489 (S.w443008 _ _)))
    conv_lhs => rw [← natCast_zsmul, hN', w546601 a]
    simp only [mul_smul (4 * l), ← Finset.smul_sum]
    module
  rw [← show ψ (N • a) = _ from le_antisymm ((sh _).trans_le (le _ _)) ((sh _).symm.trans_le (le _ _))] at s1 s2
  obtain ⟨w624511, w886459⟩ := w823203 a N
  have w314287 : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ w617143 ?_
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero w314287
    rw [hx]
    generalize n ^ 2 = y
    have : 3 * ((e + 2) * e) * (y + 1) * (x + 1) = e * (x + 1 + 1) + (e + 2) * (e * ((x + 1) * y + 1)) +
      e * (2 * (e + 2) * (x + 1) * y + (3 * e + 5) * x + 2 * e + 2) := by ring
    exact this ▸ Nat.le_add_right _ _
  refine ⟨(w692547 a).trans (le_of_pow_le_pow_left₀ w314287 zero_le' (w624511.trans ((mul_le_mul' le_rfl s1).trans b))),
    fun i => ((cm a i : ℕ) : ℤ), (one_le_pow_iff_of_nonneg zero_le' w314287).1 (s2.trans ((mul_le_mul' le_rfl w886459).trans ?_))⟩
  rw [mul_pow _ (ν _), ← mul_assoc, mul_comm (_ ^ (e * ((N * n) ^ 2 + 1)))]
  exact mul_le_mul' b le_rfl

theorem w123882 {l : ℕ} (hl : 0 < l) (k : ℤ) : w977481 (2 * l) k ^ (32 * l ^ 2) = 1 := by
  rw [w292825.w574779, ← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast,
    (w292825.w922891 (by positivity)).pow_eq_one, _root_.one_zpow]

theorem w991681 (w419095 : w055004) (tr : w975152) : ∃ e : ℕ, ∀ g r M (c₀ : w529675 g M), 4 ∣ M → 0 < M → ∀ T ∈ w982834 g r,
    w228282.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.v343061 (w228282.co M) (none, c₀) T c) ≤ B) →
    (∃ U, w161086 U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.v343061 (w228282.co M) (none, c₀) T c)) → ∀ (a : v574918 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (w204465 (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : v574918 g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (w204465 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • v504839 m)) := by
  obtain ⟨e, h⟩ := v536558 w419095 tr
  refine ⟨e, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
  have w702372 : 0 < M * L := Nat.mul_pos hM hL
  have v2 : 0 < O.valuation 2 := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 two_ne_zero)
  refine h g r M c₀ h4 hM T hT n0 L hL _ O.valuation ⊤ _ B
    (one_le_pow₀ ((one_le_inv₀ v2).2 ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)))) hB (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * L) ^ 2) (by positivity)).1 (by
      rw [← map_pow, w123882 w702372, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => ?_) fun a => ?_
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (f i)
    refine ⟨i, ?_⟩
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos v2 g), ← map_pow, ← map_mul, e]
    exact O.valuation.map_sum_le fun k _ => hi k
  · obtain ⟨m, hm⟩ := (w175446 w419095 w702372 c₀ hT n0).nz a
    exact ⟨(2 : ℤ) • m, O.valuation.ne_zero_iff.2 (by rwa [w099160, ← mul_smul, mul_comm _ (2 : ℤ)])⟩

theorem w065923 {a : v574918 (g + r)} {L n : ℕ} (M : ℕ) (h : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n) :
    ∑ j, |((M : ℤ) • a) (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n := by
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)).trans_eq (by ring)

theorem w827874 (w419095 : w055004) (tr : w975152) : w481271 := by
  obtain ⟨e, h⟩ := w991681 w419095 tr
  refine ⟨e, fun g r M c₀ w008945 hM T hT O B n0 v2 hB h1 h2 L n a hL ha => ?_⟩
  have := (h g r M c₀ (Dvd.dvd.trans ⟨16, rfl⟩ w008945) hM T hT n0 L hL O B hB
    (fun c => ((O.valuation_le_one_iff _).2 (h1 c)).trans hB) h2 _ n (w065923 M ha)).1
  rwa [w202543 hM, v2, inv_one, one_pow, mul_one] at this

end w228282.w642562.K
