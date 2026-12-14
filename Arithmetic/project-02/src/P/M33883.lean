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
  simp only [w022620, w247121, v512875, Int.cast_sub, Int.cast_natCast]

theorem w124109 {n : ℕ} (x : Fin n → M.W) :
    v089970 M.W (w165934 (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [w830422, w165934]
  · simp [w830422, w165934, coeff_X_pow, Fin.val_inj]

theorem w581434 {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    v089970 M.W (trunc K q q') x = fun i => x (Fin.castLE h i) :=
  w216599 (Fin.castLE h) _ (fun k => by simp) (fun k i hi => ite_eq_right fun e => hi (Fin.ext e.symm)) x

theorem w121207 {e : ℕ} (j : Fin e) (x : Fin e → M.W) : v089970 M.W (v724479 K e j) x () = x j :=
  congrFun (w216599 (fun _ => j) _ (fun k => by simp)
    (fun k i hi => ite_eq_right fun e => hi (Fin.ext e)) x) ()

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : w657597 M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def v762676 (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.w324956 g n ⊓ w247121 s n N

theorem w570909 : v762676 𝔟 s g n N ≤ w247121 s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem w316462 {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.w324956 g (n + 1)).1 ↔ x ∈ (𝔟.w324956 g n).1 := by
  rw [← w124109, ← v205885, 𝔟.w646632 hg]

theorem w178770 (h : s (N + 1) = ⊥) :
    v762676 𝔟 s g (n + 1) (N + 1) = (v762676 𝔟 s g n N).map (w165934 (X ^ 1) n (n + 1)) := by
  have idx : ∀ i : Fin n, N + 1 - (i.succ : ℕ) = N - i := fun i => by simp
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · have h₀ : y 0 = 0 := by simpa [h, w680132] using w164950.1 hy.2 0
    have e : (Fin.cons 0 (Fin.tail y) : Fin (n + 1) → M.W) = y := by rw [← h₀, Fin.cons_self_tail]
    refine ⟨Fin.tail y, ⟨(w316462 𝔟 hg).1 (e.symm ▸ hy.1), w164950.2 fun i => ?_⟩, (w124109 _).trans e⟩
    rw [← idx]
    exact w164950.1 hy.2 i.succ
  · rintro ⟨x, hx, rfl⟩
    rw [w124109]
    refine ⟨(w316462 𝔟 hg).2 hx.1, w164950.2 fun i => Fin.cases (Submodule.zero_mem _) (fun i => ?_) i⟩
    rw [idx]
    exact w164950.1 hx.2 i

theorem w659273 (h : s (N - n) = ⊤) :
    (v762676 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = v762676 𝔟 s g n N := by
  have e : w247121 s (n + 1) N = (w247121 s n N).v663963 (trunc K n (n + 1)) := Sub.ext fun x => by
    rw [v205885, w581434 n.le_succ, w164950, w164950, Fin.forall_fin_succ']
    simp only [Fin.val_last, h, w425913, and_true]
    rfl
  rw [v762676, e, w394889, 𝔟.w147143 hg n.le_succ, v762676]

theorem w804308 (h : s (N + 1) = ⊥) : w322504.w553964 (v762676 𝔟 s g (n + 1) (N + 1)) = w322504.w553964 (v762676 𝔟 s g n N) := by
  rw [w178770 𝔟 s hg h, w322504.w361357 (w165934 (X ^ 1) n (n + 1)) (v762676 𝔟 s g n N),
    w011500 (by simp) n 1 (by simp), inf_bot_eq, w322504.w629957, add_zero]

theorem w965928 (h : s (N - n) = ⊤) : w322504.w553964 (v762676 𝔟 s g (n + 1) N) = w322504.w553964 (v762676 𝔟 s g n N) + 𝔟.v857391 := by
  have ker : Sub.v663963 (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ w247121 s (n + 1) N := fun x hx => by
    rw [v205885, w581434 n.le_succ, v860310] at hx
    refine w164950.2 fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.val_last, h, w425913]
    · exact (show x i.castSucc = 0 from congrFun hx i) ▸ Submodule.zero_mem _
  have h₁ := w322504.w361357 (trunc K n (n + 1)) (v762676 𝔟 s g (n + 1) N)
  have h₂ := w322504.w361357 (trunc K n (n + 1)) (𝔟.w324956 g (n + 1))
  rw [w659273 𝔟 s hg h, v762676, inf_assoc, inf_eq_right.2 ker] at h₁
  rw [𝔟.w147143 hg n.le_succ, 𝔟.w476950 hg, 𝔟.w476950 hg] at h₂
  push_cast at h₂
  rw [v762676]
  linarith

theorem w936900 (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    w322504.w553964 (v762676 𝔟 s g (n + 1) N) - w322504.w553964 (v762676 𝔟 s g (n + 1) (N + 1)) = 𝔟.v857391 := by
  rw [w804308 𝔟 s hg h₀, w965928 𝔟 s hg h₁, add_sub_cancel_left]

end w904492.w122954
end w357961
