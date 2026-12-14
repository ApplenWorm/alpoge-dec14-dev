module
public import P.M47120
public import P.M04924

@[expose] public section

open scoped BigOperators
namespace w883580
open w357961 w357961.w080701

namespace w169977
variable (L : w169977)

def w051199 {w297251 : ℕ} (T : w131897 → ZMod w297251) (j : ℕ) : w131897 → ℤ := if j < L.n then w136914 (L.X j) else w136914 T

def w366541 : w131897 → ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) :=
  fun ω k => L.X k ω

def w090877 : w131897 → ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
    (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) :=
  fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.w007812 j ω, L.w065886 j ω))

theorem w317875 : w369767 L.w366541 ∧ w369767 L.w090877 ∧ Indep L.w366541 L.w090877 :=
  w250976.mp L.w405995

theorem w145340 {j : ℕ} (hj : j < L.n) : w369767 (L.X j) :=
  ((w834876 (E := fun k : Fin L.n => L.X k)).mp L.w317875.1).1 ⟨j, hj⟩

theorem w359557 : w369767 L.Z :=
  w063112.w812984 (E' := fun ω => (L.R ω, fun j : Fin L.N => (L.w007812 j ω, L.w065886 j ω))) L.w317875.2.1

theorem w781450 : w369767 L.R :=
  w063112.w812984 (E' := fun ω => fun j : Fin L.N => (L.w007812 j ω, L.w065886 j ω))
    (w063112.w949131 (E := L.Z) L.w317875.2.1)

theorem w266352 : w369767 (v908891 L.w366541 L.Z) :=
  w250976.mpr ⟨L.w317875.1, L.w359557,
    L.w317875.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩

theorem w983933 : w369767 (v908891 L.w366541 L.R) :=
  w250976.mpr ⟨L.w317875.1, L.w781450,
    L.w317875.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg (fun p => p.2.1) h)⟩

def w544753 {w297251 : ℕ} (j : ℕ) (hj : j < L.n) :
    ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod w297251 →+
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - j - 1) + L.b₀)) ×
        (((k : {k : Fin L.n // j < (k : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k.1 - 1) + L.b₀))) ×
          ZMod w297251) where
  toFun p := (p.1 ⟨j, hj⟩, (fun k => p.1 k.1, p.2))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem w285939 {w297251 : ℕ} (j : ℕ) (hj : j < L.n) :
    Function.Surjective (L.w544753 (w297251 := w297251) j hj) := by
  rintro ⟨a, f, t⟩
  refine ⟨(Function.update (fun k : Fin L.n => if h : j < (k : ℕ) then f ⟨k, h⟩ else 0) ⟨j, hj⟩ a, t), ?_⟩
  simp only [w544753, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self, Prod.mk.injEq, true_and,
    and_true]
  funext k
  have hk : k.1 ≠ ⟨j, hj⟩ := fun h => by have := k.2; rw [h] at this; simp at this
  rw [Function.update_of_ne hk, dif_pos k.2]

theorem w381058 {w297251 : ℕ} [NeZero w297251] (T : w131897 → ZMod w297251) (hT : w369767 (v908891 L.w366541 T)) {j : ℕ}
    (hj : j < L.n + 1) : Indep (L.w051199 T j) (w723862 (L.n + 1) (L.w051199 T) (j + 1)) := by
  by_cases hjn : j < L.n
  · have hU := w369767.comp hT (w904530 (L.w544753 j hjn) (L.w285939 j hjn))
    have hI := (w250976.mp hU).2.2
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [w051199, if_pos hjn, w136914]
      simp only [Function.comp, w544753, AddMonoidHom.coe_mk, ZeroHom.coe_mk, v908891, w366541] at h
      rw [h]
    · simp only [Function.comp, w544753, AddMonoidHom.coe_mk, ZeroHom.coe_mk, v908891, w366541,
        Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      funext i
      simp only [w723862, w051199]
      by_cases hlt : j + 1 + (i : ℕ) < L.n
      · rw [if_pos hlt]
        have := congrFun h1 ⟨⟨j + 1 + i, hlt⟩, by simp only; omega⟩
        simp only at this
        simp only [w136914]
        rw [this]
      · rw [if_neg hlt]
        simp only [w136914, h2]
  · have hloc : Loc (L.w051199 T j) := by
      simp only [w051199, if_neg hjn]
      exact Loc.comp (w063112.w949131 hT).1 (fun x : ZMod w297251 => ((x.val : ℕ) : ℤ))
    exact (v724198.w873154 hloc).mono (fun _ _ h => h)
      (fun ω ω' _ => funext fun i => absurd i.isLt (by omega))

theorem w119739 : L.w641148 L.n = w136914 L.Z := by
  simp [w641148, w705506]

theorem w659431 (top : w131897 → ℤ) : L.small top L.n = top := by
  simp [small, w698976]

theorem w210613 (k : ℕ) : (L.B₀ : ℝ) ≤ L.w990750 k := by
  have h1 : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  exact_mod_cast Nat.pow_le_pow_right h1 (by omega)

theorem w920714 : (0 : ℝ) < L.B₀ := by
  exact_mod_cast pow_pos L.q₀.2.pos _

theorem w162468 {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : w131897 → (Fin (L.n + 1) → ZMod m), w369767 E ∧
      v780494 (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ w398963 m (L.w299127 k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, w904687, w748464⟩ := w333912 L.n k m hk (L.s : ℤ) 1 (L.w051199 L.Z) (L.w299127 k)
    (fun j => if j < L.n then (m : ℝ) / L.w990750 j else (m : ℝ) / L.B₀) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.w990750 j, inferInstance, L.X j, L.w145340 hjn, by simp [w051199, hjn], by simp [hjn]⟩
      · exact ⟨L.B₀, inferInstance, L.Z, L.w359557, by simp [w051199, hjn], by simp [hjn]⟩)
    (fun j hj => L.w381058 L.Z L.w266352 hj)
    (fun j hj => by simp [w299127, w051199, hj, show j < L.n by omega])
    (fun w999132 => by simp [w299127, w051199, show ¬ L.n < k by omega, w119739])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (v724198.w262259 fun ω => ?_)) (L.w622658 hjn)
      have e1 : L.w299127 k j = L.w641148 j := by simp [w299127, show ¬ j < k by omega]
      have e2 : L.w051199 L.Z j = w136914 (L.X j) := by simp [w051199, hjn]
      have w694113 : (if j + 1 = L.n then (1 : ℤ) * L.w299127 k L.n ω else L.w299127 k (j + 1) ω) =
          L.w641148 (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, one_mul, h1]
          simp [w299127, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [w299127, show ¬ j + 1 < k by omega]
      rw [e1, e2, w694113])
  refine ⟨E, w904687, le_trans w748464 ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hε : ∀ j ∈ (Finset.univ : Finset (Fin (L.n + 1))),
      (if (j : ℕ) < L.n then (m : ℝ) / L.w990750 j else (m : ℝ) / L.B₀) ≤ m / L.B₀ := by
    intro j _
    split_ifs
    · exact div_le_div_of_nonneg_left (by positivity) L.w920714 (L.w210613 j)
    · exact le_rfl
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  rw [h1, h2]
  have hX : (0 : ℝ) ≤ ((L.n : ℝ) + 1) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hu]

theorem w286444 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : w131897 → (Fin (L.n + 1) → ZMod m), w369767 E ∧
      v780494 (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ w398963 m (L.w143513 c k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + 2 * m / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, w904687, w748464⟩ := w333912 L.n k m hk (L.q₀ : ℤ) c (L.w051199 L.R) (L.w143513 c k)
    (fun j => if j < L.n then (m : ℝ) / L.w990750 j else (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.w990750 j, inferInstance, L.X j, L.w145340 hjn, by simp [w051199, hjn], by simp [hjn]⟩
      · exact ⟨(L.q₀ : ℕ) ^ L.b₁, inferInstance, L.R, L.w781450, by simp [w051199, hjn],
          by simp [hjn]⟩)
    (fun j hj => L.w381058 L.R L.w983933 hj)
    (fun j hj => by simp [w143513, w051199, hj, show j < L.n by omega])
    (fun w999132 => by simp [w143513, w051199, show ¬ L.n < k by omega])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (v724198.w262259 fun ω => ?_)) (L.w518655 hc hjn)
      have e1 : L.w143513 c k j = L.small (L.w603930 c) j := by
        simp [w143513, show ¬ j < k by omega, show j ≠ L.n by omega]
      have e2 : L.w051199 L.R j = w136914 (L.X j) := by simp [w051199, hjn]
      have w694113 : (if j + 1 = L.n then c * L.w143513 c k L.n ω else L.w143513 c k (j + 1) ω) =
          L.small (L.w603930 c) (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, h1, w659431]
          simp [w143513, w603930, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [w143513, show ¬ j + 1 < k by omega, h1]
      rw [e1, e2, w694113])
  refine ⟨E, w904687, le_trans w748464 ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hR : (0 : ℝ) ≤ (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false]
  have hε : ∀ i ∈ (Finset.univ : Finset (Fin L.n)), (m : ℝ) / L.w990750 i ≤ m / L.B₀ := fun i _ =>
    div_le_div_of_nonneg_left (by positivity) L.w920714 (L.w210613 i)
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  have h3 : 2 * (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ = 2 * ((m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by ring
  rw [h1, h2, h3]
  have hX : (0 : ℝ) ≤ (L.n : ℝ) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hB, hR, hu]
end w169977
end w883580
