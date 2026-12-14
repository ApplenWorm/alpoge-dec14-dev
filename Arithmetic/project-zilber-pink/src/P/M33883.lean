module
public import P.M47215

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w122954
variable {K : Type} [Field K] {M : w322504.{0} K}

def w247121 (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := w264436 fun i : Fin n => s (N - i)

theorem w164950 {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (w247121 s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).v602622 := w380618 _ x

theorem w701747 {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    w247121 s n N ≤ w247121 s' n N' := w096462 fun i => h i

theorem w332834 {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : w247121 s n (N + 1) ≤ w247121 s n N :=
  w701747 fun _ => hs (by omega)

theorem w403391 (z : M.F) (R : ℕ) : w022620 z R = w247121 (v512875 z) (2 * R) R := by
  simp [w022620, w247121, v512875]

theorem w124109 {n : ℕ} (x : Fin n → M.W) :
    v089970 M.W (w165934 (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  cases r using Fin.cases <;> simp [w830422, w165934, ← pow_succ', coeff_X_pow, Fin.val_inj]

theorem w581434 {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    v089970 M.W (trunc K q q') x = fun i => x (Fin.castLE h i) := by
  funext i
  rw [w830422, Finset.sum_eq_single (Fin.castLE h i)]
  · simp [trunc]
  · intro j _ hj
    simp [trunc, Fin.ext_iff] at hj ⊢
    omega
  · simp

theorem w121207 {e : ℕ} (j : Fin e) (x : Fin e → M.W) : v089970 M.W (v724479 K e j) x () = x j := by
  simp [w830422, v724479, Fin.val_inj]

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : w657597 M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def v762676 (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.w324956 g n ⊓ w247121 s n N

theorem w570909 : v762676 𝔟 s g n N ≤ w247121 s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem w316462 {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.w324956 g (n + 1)).1 ↔ x ∈ (𝔟.w324956 g n).1 := by
  rw [← 𝔟.w646632 hg n 1, v205885, w124109]

theorem w178770 (h : s (N + 1) = ⊥) :
    v762676 𝔟 s g (n + 1) (N + 1) = (v762676 𝔟 s g n N).map (w165934 (X ^ 1) n (n + 1)) := by
  refine w998530 fun y => ?_
  simp only [v762676, v501117, v695908, w164950, w124109]
  constructor
  · rintro ⟨hj, hw⟩
    have h' := hw 0
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, h] at h'
    have hy : y = Fin.cons 0 (Fin.tail y) := by
      rw [← show y 0 = 0 from congrFun (v860310.1 h') ()]
      exact (Fin.cons_self_tail y).symm
    rw [hy] at hj
    exact ⟨Fin.tail y, ⟨(w316462 𝔟 hg).1 hj, fun i => by simpa [Fin.tail] using hw i.succ⟩, hy.symm⟩
  · rintro ⟨x, ⟨hj, hw⟩, rfl⟩
    refine ⟨(w316462 𝔟 hg).2 hj, Fin.cases (zero_mem _) fun j => ?_⟩
    simpa using hw j

theorem w659273 (h : s (N - n) = ⊤) :
    (v762676 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = v762676 𝔟 s g n N := by
  have ht := Nat.le_succ n
  refine w998530 fun y => ?_
  rw [v501117]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [v762676, v695908, w164950] at hx ⊢
    rw [← 𝔟.w147143 hg ht, v501117]
    refine ⟨⟨x, hx.1, rfl⟩, fun i => ?_⟩
    rw [w581434 ht]
    exact hx.2 (Fin.castLE ht i)
  · intro hy
    rw [v762676, v695908, w164950, ← 𝔟.w147143 hg ht, v501117] at hy
    obtain ⟨⟨x, hx, rfl⟩, hw⟩ := hy
    refine ⟨x, v695908.2 ⟨hx, w164950.2 fun i => ?_⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      have := hw j
      rwa [w581434 ht] at this

theorem w804308 (h : s (N + 1) = ⊥) : w322504.w553964 (v762676 𝔟 s g (n + 1) (N + 1)) = w322504.w553964 (v762676 𝔟 s g n N) :=
  by
  have hk : v663963 (w165934 (X ^ 1 : K[X]) n (n + 1)) (⊥ : M.Sub (Fin (n + 1))) = ⊥ := by
    refine w998530 fun x => ?_
    simp only [v205885, v860310, w124109]
    simp [funext_iff, Fin.forall_fin_succ]
  rw [w178770 𝔟 s hg h, w322504.w361357 (w165934 (X ^ 1) n (n + 1)) (v762676 𝔟 s g n N), hk, inf_bot_eq,
    w322504.w629957, add_zero]

theorem w965928 (h : s (N - n) = ⊤) : w322504.w553964 (v762676 𝔟 s g (n + 1) N) = w322504.w553964 (v762676 𝔟 s g n N) + 𝔟.v857391 :=
  by
  have ht := Nat.le_succ n
  have hw : v663963 (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ w247121 s (n + 1) N := by
    intro x hx
    rw [v205885, v860310, w581434 ht] at hx
    refine w164950.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      rw [show x (Fin.castSucc j) = 0 from congrFun hx j]
      exact zero_mem _
  have e2 := w322504.w361357 (trunc K n (n + 1)) (v762676 𝔟 s g (n + 1) N)
  have w694113 := w322504.w361357 (trunc K n (n + 1)) (𝔟.w324956 g (n + 1))
  rw [w659273 𝔟 s hg h] at e2
  rw [𝔟.w147143 hg ht, 𝔟.w476950 hg, 𝔟.w476950 hg] at w694113
  simp only [v762676, inf_assoc, inf_eq_right.2 hw] at e2 ⊢
  push_cast at w694113
  linarith

theorem w936900 (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    w322504.w553964 (v762676 𝔟 s g (n + 1) N) - w322504.w553964 (v762676 𝔟 s g (n + 1) (N + 1)) = 𝔟.v857391 := by
  rw [w804308 𝔟 s hg h₀, w965928 𝔟 s hg h₁]
  ring

end w904492.w122954
end w357961
