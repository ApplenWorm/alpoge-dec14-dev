module
public import P.M00621
public import P.M15793

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961 w357961.w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace w865716
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

theorem w162468 {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : w131897 → (Fin (G.n + 1) → w778835 D m), w369767 E ∧
      v780494 (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ w909024 b m (G.w299127 k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.w892916
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := w264918 (Fin (G.n + 1) → w778835 D m) (v724198.w307206 ())
    refine ⟨E, hE, ?_⟩
    rw [v724198.w206529 fun ω ⟨j, _, w713276⟩ => w713276 (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  by_cases w172686 : m ≤ G.B₀
  · obtain ⟨F, hF, w826622⟩ := w069596.w596383 G G.Z (w069596.w815145 G) m w172686 w172686
    have w800715 : ∀ j < k, G.w299127 k j = w069596.w185648 G G.Z j := fun j hj => by
      unfold w299127 w069596.w185648
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.w299127 k G.n = w069596.w185648 G G.Z G.n := fun w999132 => by
      unfold w299127 w069596.w185648
      rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _)]
      funext ω
      simp [w641148, w705506]
    have hchain : ∀ j, k < j → j < G.n →
        v780494 (fun ω => G.w299127 k j ω ≠ w069596.w185648 G G.Z j ω +
          (fun _ => ((G.s : ℕ) : 𝓞 L)) j * G.w299127 k (j + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
      intro j hkj hjn
      have e1 : G.w299127 k j = G.w641148 j := by unfold w299127; rw [ite_eq_right (by omega)]
      have e2 : G.w299127 k (j + 1) = G.w641148 (j + 1) := by unfold w299127; rw [ite_eq_right (by omega)]
      have w694113 : w069596.w185648 G G.Z j = fun ω => w136914 b (G.X j ω) := by
        unfold w069596.w185648; rw [ite_eq_left hjn]
      rw [e1, e2, w694113]
      exact G.w622658 hjn
    obtain ⟨E, hE, w748464⟩ := w609915.w231328 b G.n k (fun _ => ((G.s : ℕ) : 𝓞 L)) hk
      (w069596.w185648 G G.Z) (G.w299127 k) hF _ w826622 (by positivity) w800715 htop hchain
    refine ⟨E, hE, le_trans w748464 ?_⟩
    rw [w069596.w695070]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hy : (0 : ℝ) ≤ Fintype.card D / (G.u : ℝ) := by positivity
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx, mul_nonneg hn hy]
  · obtain ⟨E, hE, -⟩ := w264918 (Fin (G.n + 1) → w778835 D m) (v724198.w307206 ())
    refine ⟨E, hE, le_trans (v724198.w019106 _) ?_⟩
    have h1 : (1 : ℝ) ≤ m / G.B₀ := by
      rw [le_div_iff₀ hB, one_mul]
      exact_mod_cast (not_le.mp w172686).le
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u := by
      have : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
      rw [mul_div_assoc]
      nlinarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

theorem w286444 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : w131897 → (Fin (G.n + 1) → w778835 D m), w369767 E ∧
      v780494 (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ w909024 b m (G.w143513 c₀ k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.w005243 + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.w892916
  have hQ : (0 : ℝ) < G.w005243 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.w005243)
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := w264918 (Fin (G.n + 1) → w778835 D m) (v724198.w307206 ())
    refine ⟨E, hE, ?_⟩
    rw [v724198.w206529 fun ω ⟨j, _, w713276⟩ => w713276 (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) ≤ G.n := by positivity
  by_cases hm : m ≤ G.B₀ ∧ m ≤ G.w005243
  · obtain ⟨F, hF, w826622⟩ :=
      w069596.w596383 G G.R (w069596.w558079 G) m hm.1 hm.2
    have w800715 : ∀ j < k, G.w143513 c₀ k j = w069596.w185648 G G.R j := fun j hj => by
      unfold w143513 w069596.w185648
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.w143513 c₀ k G.n = w069596.w185648 G G.R G.n := fun w999132 => by
      unfold w143513 w069596.w185648
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (lt_irrefl _)]
    have hchain : ∀ j, k < j → j < G.n →
        v780494 (fun ω => G.w143513 c₀ k j ω ≠ w069596.w185648 G G.R j ω +
          (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.w143513 c₀ k (j + 1) ω) ≤
            1 / (G.u : ℝ) := by
      intro j hkj hjn
      have e1 : G.w143513 c₀ k j = G.small (G.w603930 c₀) j := by
        unfold w143513; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have w694113 : ∀ ω, w069596.w185648 G G.R j ω = w136914 b (G.X j ω) := fun ω => by
        unfold w069596.w185648; rw [ite_eq_left hjn]
      have e2 : ∀ ω, (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.w143513 c₀ k (j + 1) ω =
          G.π j * G.small (G.w603930 c₀) (j + 1) ω := fun ω => by
        by_cases hj1 : j + 1 = G.n
        · have hs : G.small (G.w603930 c₀) (j + 1) = G.w603930 c₀ := by
            unfold small
            rw [show G.n - (j + 1) = 0 by omega]
            rfl
          have hh : G.w143513 c₀ k (j + 1) = fun ω => w136914 b (G.R ω) := by
            unfold w143513; rw [ite_eq_right (by omega), ite_eq_left hj1]
          simp only [ite_eq_left hj1, hs, hh, w603930, mul_assoc]
        · have hh : G.w143513 c₀ k (j + 1) = G.small (G.w603930 c₀) (j + 1) := by
            unfold w143513; rw [ite_eq_right (by omega), ite_eq_right hj1]
          simp only [ite_eq_right hj1, hh, mul_one]
      refine le_trans (le_of_eq (v724198.w262259 fun ω => ?_)) (G.w518655 hc hjn)
      rw [e1, w694113 ω, e2 ω]
    obtain ⟨E, hE, w748464⟩ := w609915.w231328 b G.n k
      (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) hk
      (w069596.w185648 G G.R) (G.w143513 c₀ k) hF _ w826622 (by positivity) w800715 htop hchain
    refine ⟨E, hE, le_trans w748464 ?_⟩
    rw [w069596.w695070]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hz : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.w005243 := by positivity
    have hy : (G.n : ℝ) * (1 / G.u) ≤ ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) :=
      mul_le_mul (by linarith) (div_le_div_of_nonneg_right hd hu0.le) (by positivity) (by positivity)
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.w005243 + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + 2 * (Fintype.card D * (m : ℝ) / G.w005243) +
          ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx]
  · obtain ⟨E, hE, -⟩ := w264918 (Fin (G.n + 1) → w778835 D m) (v724198.w307206 ())
    refine ⟨E, hE, le_trans (v724198.w019106 _) ?_⟩
    have h0 : (0 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by positivity
    have w918091 : (0 : ℝ) ≤ 2 * m / G.w005243 := by positivity
    have w737427 : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.w005243 + ((G.n : ℝ) + 1) / G.u := by
      rcases not_and_or.mp hm with h | h
      · have h1 : (1 : ℝ) ≤ m / G.B₀ := by
          rw [le_div_iff₀ hB, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by
          rw [mul_div_assoc]
          nlinarith
        linarith
      · have h1 : (1 : ℝ) ≤ m / G.w005243 := by
          rw [le_div_iff₀ hQ, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * m / G.w005243 := by
          rw [mul_div_assoc]
          linarith
        linarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

end w865716
end w883580.Field
