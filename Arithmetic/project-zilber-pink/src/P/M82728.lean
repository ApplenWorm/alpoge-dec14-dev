module
public import P.M48473

@[expose] public section

open scoped BigOperators
namespace w883580
open w357961 w357961.w080701

namespace w169977
variable (L : w169977)

theorem w975867 : L.w641148 L.n = w136914 L.Z := by
  simp [w641148, w705506]

theorem w688566 {k : ℕ} (hk : k < L.n) (ω : w131897) :
    L.w641148 k ω = (((w136914 (L.X k) ω + (L.s : ℤ) * L.w641148 (k + 1) ω : ℤ) : ZMod (L.M k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [w641148, h, w705506]
  rw [h']

theorem w046352 {k : ℕ} (hk : k ≤ L.n) (ω : w131897) : 0 ≤ L.w641148 k ω ∧ L.w641148 k ω < L.M k := by
  rcases Nat.lt_or_ge k L.n with h | h
  · rw [L.w688566 h]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = L.n := le_antisymm hk h
    subst hk'
    rw [L.w975867]
    simp only [w136914, M, Nat.sub_self, mul_zero, zero_add]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem w043415 {j : ℕ} (hj : j ≤ L.n) {ω ω' : w131897}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (w512847 : L.Z ω = L.Z ω') :
    L.w705506 j ω = L.w705506 j ω' := by
  induction j with
  | zero => simp [w705506, w136914, w512847]
  | succ j ih =>
    simp only [w705506, w136914]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem w222780 (top : w131897 → ℤ) : L.small top L.n = top := by
  simp [small, w698976]

theorem v707503 (top : w131897 → ℤ) {k : ℕ} (hk : k < L.n) (ω : w131897) :
    L.small top k ω =
      (((w136914 (L.X k) ω + (L.q₀ : ℤ) * L.small top (k + 1) ω : ℤ) : ZMod (L.w990750 k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [small, h, w698976]
  rw [h']

theorem w718636 (top : w131897 → ℤ) {k : ℕ} (hk : k < L.n) (ω : w131897) :
    0 ≤ L.small top k ω ∧ L.small top k ω < L.w990750 k := by
  rw [L.v707503 top hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem w404997 {c : ℤ} (hc : c = 0 ∨ c = 1) (ω : w131897) :
    0 ≤ L.w603930 c ω ∧ L.w603930 c ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
  have h0 : (0 : ℤ) ≤ w136914 L.R ω := Int.natCast_nonneg _
  have h1 : w136914 L.R ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
    simp only [w136914]; exact_mod_cast ZMod.val_lt _
  have hp : (0 : ℤ) < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := pow_pos (by exact_mod_cast L.q₀.2.pos) _
  rcases hc with rfl | rfl <;> simp [w603930] <;> omega

theorem w840390 (top : w131897 → ℤ) {j : ℕ} (hj : j ≤ L.n) {ω ω' : w131897}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (ht : top ω = top ω') :
    L.w698976 top j ω = L.w698976 top j ω' := by
  induction j with
  | zero => simp [w698976, ht]
  | succ j ih =>
    simp only [w698976, w136914]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem w048618 {k : ℕ} (hk : k ≤ L.n) :
    w704569 (L.w641148 k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  exact L.w043415 (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem w681503 (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    w704569 (L.small (L.w603930 c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  have hR : L.R ω = L.R ω' := congrArg Prod.snd h
  refine L.w840390 _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [w603930, w136914, hR]

def w816674 {k : ℕ} (hk : k < L.n) :=
  fun ω : w131897 => ((fun j : {j : Fin L.n // j ≠ ⟨k, hk⟩} => L.X j ω), L.Z ω, L.R ω,
    fun j : Fin L.N => (L.w007812 j ω, L.w065886 j ω))

theorem w445046 {k : ℕ} (hk : k < L.n) : w369767 (v908891 (L.X k) (L.w816674 hk)) := by
  have h := w063112.w523873 L.w405995
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin L.n) fun j : Fin L.n =>
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (j : ℕ) - 1) + L.b₀))).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem w790065 {k : ℕ} (hk : k < L.n) : w369767 (L.X k) := (w250976.1 (L.w445046 hk)).1

theorem w495124 {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.w816674 hk) :=
  (w250976.1 (L.w445046 hk)).2.2

theorem w083633 : w369767 L.Z :=
  w063112.w812984 (w250976.1 L.w405995).2.1

theorem w161581 {Γ Δ Θ : Type} {A : w131897 → Γ} {B : w131897 → Δ} {C : w131897 → Θ} (h : w704569 A B) (h' : w704569 B C) :
    w704569 A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem w068776 {k : ℕ} (hk : k < L.n) :
    w704569 (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.Z ω)) (L.w816674 hk) := by
  intro ω ω' h
  simp only [w816674, Prod.mk.injEq] at h
  obtain ⟨hX, w512847, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) w512847
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem w061154 {k : ℕ} (hk : k < L.n) :
    w704569 (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.R ω)) (L.w816674 hk) := by
  intro ω ω' h
  simp only [w816674, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem w439905 {k : ℕ} (hk : k < L.n) : Indep (L.X k) (w398963 (L.M (k + 1)) (L.w641148 (k + 1))) :=
  (L.w495124 hk).mono (w063112.w656511 _)
    (w161581 (w063112.w733382 (L.w641148 (k + 1)) fun z : ℤ => (z : ZMod (L.M (k + 1))))
      (w161581 (L.w048618 (by omega)) (L.w068776 hk)))

theorem w415534 (c : ℤ) {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.small (L.w603930 c) (k + 1)) :=
  (L.w495124 hk).mono (w063112.w656511 _)
    (w161581 (L.w681503 c (by omega)) (L.w061154 hk))

theorem w660966 {k : ℕ} (hk : k < L.n) : L.M k = L.s * L.M (k + 1) := by
  simp only [M, s]
  rw [← pow_add]
  congr 1
  have : L.n - k = L.n - (k + 1) + 1 := by omega
  rw [this]; ring

theorem w047239 (k : ℕ) : L.w990750 k = L.u * L.M (k + 1) := by
  simp only [w990750, M, u]
  rw [← pow_add, Nat.sub_sub]
  congr 1; ring

theorem w011089 (k : ℕ) : L.s ∣ L.w990750 k := by
  simp only [s, w990750]
  apply Nat.pow_dvd_pow
  have h1 : L.b ≤ L.b₀ := le_trans (Nat.le_add_left _ _) L.w903563
  calc 2 * L.b = L.b + L.b := two_mul _
    _ ≤ L.b + L.b₀ := by omega
    _ ≤ L.b + 2 * L.b * (L.n - k - 1) + L.b₀ := Nat.add_le_add_right (Nat.le_add_right _ _) _

end w169977
end w883580
