import Mathlib
import P.M21339
import P.M13842
set_option autoImplicit false
namespace w581521.Lie
open Matrix

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem w378837 {A : Matrix ι ι ℤ} {ϖ m : ι → ℤ} (h : w038703 A ϖ m) (i : ι) (m' : ι → ℤ)
    (e : m + Pi.single i ((ϖ - m ᵥ* A) i) = m') : w038703 A ϖ m' := e ▸ w038703.s m i h

theorem w676837 (A : Matrix ι ι ℤ) (i : ι) : v375591 A (Pi.single i 1) :=
  ⟨i, 0, w038703.z, by simp⟩

theorem w408632 {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {ϖ m : ι → ℤ} (h : w038703 M ϖ m) : w038703 X (ϖ ∘ e.symm) (m ∘ e.symm) := by
  induction h with
  | z => exact w038703.z
  | s m i h ih =>
    have w573381 : ∀ j, ((m ∘ e.symm) ᵥ* X) (e j) = (m ᵥ* M) j := by
      intro j
      simp only [vecMul, dotProduct, Function.comp_apply]
      rw [← e.sum_comp]
      simp [hX]
    have key : (m + Pi.single i ((ϖ - m ᵥ* M) i)) ∘ e.symm
        = m ∘ e.symm + Pi.single (e i) ((ϖ ∘ e.symm - (m ∘ e.symm) ᵥ* X) (e i)) := by
      funext a
      obtain ⟨j, rfl⟩ := e.surjective a
      by_cases hj : j = i
      · subst hj; simp [w573381]
      · simp [Pi.single_apply, hj, e.injective.ne hj]
    rw [key]; exact w038703.s _ _ ih

theorem w706805 {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {v : ι → ℤ} (h : v375591 M v) : v375591 X (v ∘ e.symm) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨e i, m ∘ e.symm, ?_, ?_⟩
  · have h1 := w408632 e hX hm
    have h2 : M i ∘ e.symm = X (e i) := by
      funext a; obtain ⟨j, rfl⟩ := e.surjective a; simp [hX]
    rwa [h2] at h1
  · funext a; obtain ⟨j, rfl⟩ := e.surjective a
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_apply, hj, e.injective.ne hj]

theorem w492214 (e : ι ≃ κ) (v μ : κ → ℤ) : (v ∘ e) ⬝ᵥ (μ ∘ e) = v ⬝ᵥ μ := by
  simp only [dotProduct, Function.comp_apply]
  exact e.sum_comp (fun a => v a * μ a)

theorem w398672 {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {μ : κ → ℤ} (h : w301072 X μ) : w301072 M (μ ∘ e) := by
  intro v w573381
  have h1 := h _ (w706805 e hX w573381)
  have h2 : (v ∘ e.symm) ⬝ᵥ μ = v ⬝ᵥ (μ ∘ e) := by
    rw [← w492214 e (v ∘ e.symm) μ]; simp [Function.comp_def]
  rwa [h2] at h1

theorem w558767 {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {𝓜 : Set (ι → ℤ)} {𝓝 : Set (κ → ℤ)} (w286357 : ∀ μ ∈ 𝓜, μ ∘ e.symm ∈ 𝓝) (h : Ab X 𝓝) : Ab M 𝓜 := by
  obtain ⟨ϖ, ⟨h0, hW⟩, hT⟩ := h
  refine ⟨ϖ ∘ e, ⟨?_, ?_⟩, ?_⟩
  · intro hz; apply h0; funext a
    simpa using congrFun hz (e.symm a)
  · exact w398672 e (fun a b => by simp [hX]) hW
  · intro μ hμ m m' hm hm'
    have e1 : (ϖ ∘ e) ∘ e.symm = ϖ := by funext a; simp
    have h1 := w408632 e hX hm
    have h2 := w408632 e hX hm'
    rw [e1] at h1 h2
    have t := hT _ (w286357 μ hμ) _ _ h1 h2
    have e2 : (m ∘ e.symm - m' ∘ e.symm) ⬝ᵥ (μ ∘ e.symm) = (m - m') ⬝ᵥ μ := by
      rw [← w492214 e.symm (m - m') μ]; rfl
    rwa [e2] at t
end

open CartanMatrix

theorem w327521 (μ : Fin 2 → ℤ) (h : w301072 G₂ μ) : μ = 0 := by
  have s0 := h _ (w676837 G₂ 0)
  have s1 := h _ (w676837 G₂ 1)
  have w575353 := h ![2, 3] ⟨0, ![-1, -3], w378837 (w378837 (w038703.z) 1 ![0, -3] (by decide)) 0 ![-1, -3] (by decide), by decide⟩
  have r1 := h ![1, 3] ⟨0, ![0, -3], w378837 (w038703.z) 1 ![0, -3] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 w575353 r1
  simp at s0 s1 w575353 r1
  obtain ⟨z0, w617143⟩ : μ 0 = 0 ∧ μ 1 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with w277002 | w277002 | w277002 <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with w747348 | w747348 | w747348 <;>
    omega
  funext j
  fin_cases j <;> simp [z0, w617143]

theorem w285171 (μ : Fin 4 → ℤ) (h : w301072 F₄ μ) : μ = 0 := by
  have s0 := h _ (w676837 F₄ 0)
  have s1 := h _ (w676837 F₄ 1)
  have s2 := h _ (w676837 F₄ 2)
  have w624511 := h _ (w676837 F₄ 3)
  have w575353 := h ![1, 3, 4, 2] ⟨0, ![0, -3, -4, -2], w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w038703.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide), by decide⟩
  have r1 := h ![2, 3, 4, 2] ⟨0, ![-1, -3, -4, -2], w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w038703.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide)) 0 ![-1, -3, -4, -2] (by decide), by decide⟩
  have r2 := h ![1, 2, 4, 2] ⟨0, ![0, -2, -4, -2], w378837 (w378837 (w378837 (w378837 (w378837 (w038703.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide), by decide⟩
  have w080042 := h ![1, 2, 2, 2] ⟨0, ![0, -2, -2, -2], w378837 (w378837 (w378837 (w378837 (w038703.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide), by decide⟩
  have w773159 := h ![1, 1, 2, 2] ⟨0, ![0, -1, -2, -2], w378837 (w378837 (w378837 (w038703.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 3 ![0, -1, -2, -2] (by decide), by decide⟩
  have w126696 := h ![0, 1, 2, 2] ⟨1, ![0, 0, -2, -2], w378837 (w378837 (w038703.z) 2 ![0, 0, -2, 0] (by decide)) 3 ![0, 0, -2, -2] (by decide), by decide⟩
  have w884570 := h ![1, 2, 2, 0] ⟨0, ![0, -2, -2, 0], w378837 (w378837 (w378837 (w038703.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide), by decide⟩
  have w597132 := h ![1, 1, 2, 0] ⟨0, ![0, -1, -2, 0], w378837 (w378837 (w038703.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide), by decide⟩
  have w969214 := h ![0, 1, 2, 0] ⟨1, ![0, 0, -2, 0], w378837 (w038703.z) 2 ![0, 0, -2, 0] (by decide), by decide⟩
  have w841389 := h ![1, 1, 0, 0] ⟨0, ![0, -1, 0, 0], w378837 (w038703.z) 1 ![0, -1, 0, 0] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 s2 w624511 w575353 r1 r2 w080042 w773159 w126696 w884570 w597132 w969214 w841389
  simp at s0 s1 s2 w624511 w575353 r1 r2 w080042 w773159 w126696 w884570 w597132 w969214 w841389
  obtain ⟨z0, w617143, w020316, w209388⟩ : μ 0 = 0 ∧ μ 1 = 0 ∧ μ 2 = 0 ∧ μ 3 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with w277002 | w277002 | w277002 <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with w747348 | w747348 | w747348 <;>
    rcases (show μ 2 = -1 ∨ μ 2 = 0 ∨ μ 2 = 1 by omega) with w583709 | w583709 | w583709 <;>
    rcases (show μ 3 = -1 ∨ μ 3 = 0 ∨ μ 3 = 1 by omega) with w462446 | w462446 | w462446 <;>
    omega
  funext j
  fin_cases j <;> simp [z0, w617143, w020316, w209388]

section w878625
open CartanMatrix

theorem w688937 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (i : ι) :
    Pi.single i 1 ᵥ* M = M i := by
  funext j; simp [vecMul, dotProduct, Pi.single_apply]

theorem w910306 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {v : ι → ℤ}
    (h : v375591 M v) (k : ι) : v375591 M (v - Pi.single k ((v ᵥ* M) k)) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨i, _, w038703.s m k hm, ?_⟩
  rw [sub_vecMul, w688937, sub_sub]

def w936323 {N : ℕ} (v : Fin N → ℤ) (p : ℕ) : ℤ := if h : p < N then v ⟨p, h⟩ else 0

theorem w698421 {N : ℕ} (v : Fin N → ℤ) (j : Fin N) : v j = w936323 v j.val := by
  simp [w936323, j.isLt]

theorem w665660 {N : ℕ} (v : Fin N → ℤ) (p : ℕ) :
    ∑ j : Fin N, (if j.val = p then v j else 0) = w936323 v p := by
  unfold w936323
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ⟨p, h⟩ (Finset.mem_univ _)]
    · simp
    · intro b _ hb; simp only [ite_eq_right_iff]; intro hb'; exact absurd (Fin.ext hb') hb
  · apply Finset.sum_eq_zero; intro j _; have := j.isLt
    simp only [ite_eq_right_iff]; intro hj; omega

theorem w330556 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    w936323 (v - Pi.single k c) p = w936323 v p - if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold w936323
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem w909652 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    w936323 (v + Pi.single k c) p = w936323 v p + if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold w936323
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem w450983 {N : ℕ} (s : ℤ) (a b p : ℕ) :
    w936323 (fun j : Fin N => if a ≤ j.val ∧ j.val < b then s else 0) p
      = if a ≤ p ∧ p < b ∧ p < N then s else 0 := by
  unfold w936323; by_cases h : p < N <;> simp [h]

theorem w438652 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* A N) k = 2 * w936323 v k.val - (if 0 < k.val then w936323 v (k.val - 1) else 0)
      - w936323 v (k.val + 1) := by
  have e : (v ᵥ* A N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then w936323 v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, w665660]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, w665660, w665660, e2]

def w767429 (N : ℕ) (x : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ s : ℤ, a < b ∧ b ≤ N ∧ (s = 1 ∨ s = -1) ∧
  ∀ p, x p = if a ≤ p ∧ p < b then s else 0

theorem w740338 {N : ℕ} {x : ℕ → ℤ} (h : w767429 N x) (k : ℕ) (hk : k < N) :
    w767429 N (fun p => x p - if p = k then 2 * x k - (if 0 < k then x (k - 1) else 0) - x (k + 1) else 0) := by
  obtain ⟨a, b, s, hab, w369194, hs, hx⟩ := h
  simp only [hx]
  by_cases c1 : k + 1 = a
  · exact ⟨a - 1, b, s, by omega, w369194, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k = b
  · exact ⟨a, b + 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases w915672 : k = a ∧ k + 1 = b
  · exact ⟨a, b, -s, hab, w369194, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases w905775 : k = a
  · exact ⟨a + 1, b, s, by omega, w369194, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases w383179 : k + 1 = b
  · exact ⟨a, b - 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨a, b, s, hab, w369194, hs, fun p => by dsimp only; split_ifs <;> omega⟩

theorem w324165 {N : ℕ} {v : Fin N → ℤ} (h : v375591 (A N) v) : w767429 N (w936323 v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨i.val, i.val + 1, 1, by omega, by omega, by omega, fun p => ?_⟩
    unfold w936323
    by_cases h1 : p < N <;> simp [h1, Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> omega
  | s m k hm ih =>
    have e1 : A N i - m ᵥ* A N = (Pi.single i 1 - m) ᵥ* A N := by rw [sub_vecMul, w688937]
    rw [e1, ← sub_sub]
    have := w740338 ih k.val k.isLt
    convert this using 1; funext p; rw [w330556, w438652]

def w170606 (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ b ≤ N, ∀ p, y p = if p < b then 1 else 0

theorem w299159 {N : ℕ} {y : ℕ → ℤ} (h : w170606 N y) (k : ℕ) (hk : k < N) :
    w170606 N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0) - y (k + 1))) else 0) := by
  obtain ⟨b, hb, hy⟩ := h
  simp only [hy]
  by_cases c1 : k = b
  · exact ⟨b + 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k + 1 = b
  · exact ⟨b - 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨b, hb, fun p => by dsimp only; split_ifs <;> omega⟩

theorem w464655 {N : ℕ} {m : Fin N → ℤ}
    (h : w038703 (A N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : w170606 N (w936323 m) := by
  induction h with
  | z => exact ⟨0, by omega, fun p => by simp [w936323]⟩
  | s m k hm ih =>
    have := w299159 ih k.val k.isLt
    convert this using 1; funext p
    simp only [w909652, Pi.sub_apply, w438652]

theorem w177969 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 1 + d ≤ N →
    v375591 (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < a + 1 + d then 1 else 0)
  | 0, hN => by
    have := w676837 (A N) ⟨a, by omega⟩
    convert this using 1; funext j
    simp only [Pi.single_apply, Fin.ext_iff, Fin.val_mk]; split_ifs <;> omega
  | d + 1, hN => by
    have := w910306 (w177969 (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
    convert this using 1; funext j
    rw [Pi.sub_apply, w438652]
    simp only [w450983, Pi.single_apply, Fin.ext_iff, Fin.val_mk]
    split_ifs <;> omega

theorem w193460 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b ≤ N) :
    v375591 (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < b then 1 else 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact w177969 a d hb

theorem w137187 (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (w989108 : ∀ μ ∈ 𝓜, w301072 (A N) μ) :
    Ab (A N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [A_transpose]
    intro v w573381
    obtain ⟨a, b, s, hab, w369194, hs, hx⟩ := w324165 w573381
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [w665660, hx, abs_le]; split_ifs <;> omega
  · intro μ hμ m m' hm hm'
    obtain ⟨b, hb, hx⟩ := w464655 hm
    obtain ⟨b', hb', hx'⟩ := w464655 hm'
    have hM := w989108 μ hμ
    rcases lt_trichotomy b' b with hlt | heq | hgt
    · have e : m - m' = fun j : Fin N => if b' ≤ j.val ∧ j.val < b then 1 else 0 := by
        funext j; rw [Pi.sub_apply, w698421 m, w698421 m', hx, hx']; split_ifs <;> omega
      rw [e]; exact (le_abs_self _).trans (hM _ (w193460 b' b hlt hb))
    · subst heq
      have e : m - m' = 0 := by
        funext j; rw [Pi.sub_apply, w698421 m, w698421 m', hx, hx']; simp
      rw [e, zero_dotProduct]; norm_num
    · have e : m - m' = -(fun j : Fin N => if b ≤ j.val ∧ j.val < b' then 1 else 0) := by
        funext j; rw [Pi.sub_apply, Pi.neg_apply, w698421 m, w698421 m', hx, hx']
        split_ifs <;> omega
      rw [e, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ (w193460 b b' hgt hb'))

end w878625

section w753229
open CartanMatrix

theorem w424468 {N : ℕ} (f : ℕ → ℤ) (p : ℕ) :
    w936323 (fun j : Fin N => f j.val) p = if p < N then f p else 0 := by
  unfold w936323; split_ifs <;> rfl

theorem w326916 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* C N) k = 2 * w936323 v k.val - (if 0 < k.val then w936323 v (k.val - 1) else 0)
      - (if k.val + 2 = N then 2 * w936323 v (k.val + 1) else w936323 v (k.val + 1)) := by
  have hk := k.isLt
  have e : (v ᵥ* C N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if k.val + 2 = N then 2 else 1) * (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [C, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then w936323 v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, w665660]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    w665660, w665660, e2]
  split_ifs <;> ring

theorem w872194 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* B N) k = 2 * w936323 v k.val
      - (if 0 < k.val then (if k.val + 1 = N then 2 * w936323 v (k.val - 1) else w936323 v (k.val - 1)) else 0)
      - w936323 v (k.val + 1) := by
  have hk := k.isLt
  have e : (v ᵥ* B N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if k.val + 1 = N then 2 else 1) * (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [B, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if k.val + 1 = N then 2 else 1) * (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then (if k.val + 1 = N then 2 * w936323 v (k.val - 1) else w936323 v (k.val - 1)) else 0) := by
    by_cases h : 0 < k.val
    · simp only [h, if_true]; rw [← Finset.mul_sum, w665660]; split_ifs <;> ring
    · simp [h]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, w665660, w665660, e2]

theorem w793733 {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f g : ℕ → ℤ}
    (h : v375591 X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : (fun j : Fin N => g j.val) = (fun j : Fin N => f j.val) - Pi.single k (((fun j : Fin N => f j.val) ᵥ* X) k)) :
    v375591 X (fun j : Fin N => g j.val) := e ▸ w910306 h k

def w447186 (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, -1 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem w460589 {N : ℕ} {y : ℕ → ℤ} (h : w447186 N y) (k : ℕ) (hk : k < N) :
    w447186 N (fun p => y p - if p = k then 2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases w578897 : p + 1 < N
      · have h3 := hd (p + 1) w578897
        simp only [Nat.add_sub_cancel, show 0 < p + 1 from by omega, if_true] at h3
        split_ifs at h2 ⊢ <;> omega
      · have h4 := hz (p + 1) (by omega)
        rw [h4]; split_ifs at h2 ⊢ <;> omega
    by_cases c2 : p = k + 1
    · subst c2
      simp only [Nat.add_sub_cancel, show 0 < k + 1 from by omega, if_true]
      split_ifs at h2 ⊢ <;> omega
    · have h1 := hd p hp
      rw [if_neg c1]
      by_cases c0 : 0 < p
      · rw [if_pos c0, if_neg (show p - 1 ≠ k by omega)]; rw [if_pos c0] at h1; omega
      · rw [if_neg c0]; rw [if_neg c0] at h1; omega

theorem w142457 {N : ℕ} {v : Fin N → ℤ} (h : v375591 (B N) v) : w447186 N (w936323 v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · unfold w936323; rw [dif_neg (by omega)]
    · have e : ∀ q, w936323 (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
        intro q; unfold w936323
        by_cases h1 : q < N
        · simp [h1, Pi.single_apply, Fin.ext_iff]
        · simp only [h1, dite_false]; rw [if_neg (by omega)]
      rw [e, e]; split_ifs <;> omega
  | s m k hm ih =>
    have e1 : B N i - m ᵥ* B N = (Pi.single i 1 - m) ᵥ* B N := by rw [sub_vecMul, w688937]
    rw [e1, ← sub_sub]
    have := w460589 ih k.val k.isLt
    convert this using 1; funext p; rw [w330556, w872194]

def w074930 (N : ℕ) (y : ℕ → ℤ) : Prop :=
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = if p < a then 1 else 0) ∨
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = (if p < a then 1 else 2) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0))

theorem w138586 {N : ℕ} {y : ℕ → ℤ} (h : w074930 N y) (k : ℕ) (hk : k < N) :
    w074930 N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0)
        - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)))) else 0) := by
  rcases h with ⟨a, ha, hy⟩ | ⟨a, ha, hy⟩
  · have w253539 := hy k; have w223984 := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k = a ∧ a + 1 < N
    · exact Or.inl ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k = a
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases w915672 : k + 1 = a
    · exact Or.inl ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
  · have w253539 := hy k; have w223984 := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k + 1 = N ∧ a + 1 = N
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k + 1 = a
    · exact Or.inr ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases w915672 : k = a ∧ a + 1 < N
    · exact Or.inr ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩

theorem w750993 {N : ℕ} (hN : 0 < N) {m : Fin N → ℤ}
    (h : w038703 (C N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : w074930 N (w936323 m) := by
  induction h with
  | z => exact Or.inl ⟨0, by omega, fun p => by simp [w936323]⟩
  | s m k hm ih =>
    have := w138586 ih k.val k.isLt
    convert this using 1; funext p
    simp only [w909652, Pi.sub_apply, w326916]

theorem w951363 {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : v375591 X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : ∀ p, p < N → g p = f p - if p = k.val then ((fun j : Fin N => f j.val) ᵥ* X) k else 0) :
    v375591 X (fun j : Fin N => g j.val) := by
  have := w910306 h k
  convert this using 1
  funext j; rw [e j.val j.isLt]; simp [Pi.single_apply, Fin.ext_iff]

theorem w997132 {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : v375591 X (fun j : Fin N => f j.val)) (e : ∀ p, p < N → f p = g p) :
    v375591 X (fun j : Fin N => g j.val) := by
  convert h using 1; funext j; exact (e j.val j.isLt).symm

def w983728 (i p : ℕ) : ℤ := if p = i then 1 else 0

def w044865 (a b p : ℕ) : ℤ := if a ≤ p ∧ p < b then 1 else 0

theorem w278146 {N : ℕ} (X : Matrix (Fin N) (Fin N) ℤ) (i : ℕ) (hi : i < N) :
    v375591 X (fun j : Fin N => w983728 i j.val) := by
  convert w676837 X ⟨i, hi⟩ using 1; funext j; simp [w983728, Pi.single_apply, Fin.ext_iff]

theorem w572712 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    v375591 (C N) (fun j : Fin N => w044865 a (a + 1 + d) j.val)
  | 0, hN => w997132 _ (w278146 (C N) a (by omega)) (fun p _ => by simp only [w983728, w044865]; omega)
  | d + 1, hN => w951363 (N := N) (f := w044865 a (a + 1 + d)) _ (w572712 (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [w326916]; simp only [w424468]; simp only [Fin.val_mk, w044865]; omega)

theorem w498169 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) :
    v375591 (C N) (fun j : Fin N => w044865 a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact w572712 a d (by omega)

def w825061 (N a b : ℕ) (p : ℕ) : ℤ :=
  (if a ≤ p then 1 else 0) + (if b ≤ p then 1 else 0) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0)

theorem w104734 {N : ℕ} (hN : 2 ≤ N) : v375591 (C N) (fun j : Fin N => w825061 N (N - 2) (N - 1) j.val) :=
  w951363 (N := N) (f := w983728 (N - 2)) _ (w278146 (C N) (N - 2) (by omega)) ⟨N - 1, by omega⟩
    (fun p hp => by rw [w326916]; simp only [w424468]; simp only [Fin.val_mk, w825061, w983728]; omega)

theorem w627703 {N : ℕ} : ∀ d : ℕ, d + 2 ≤ N →
    v375591 (C N) (fun j : Fin N => w825061 N (N - 2 - d) (N - 1) j.val)
  | 0, hN => w997132 _ (w104734 (N := N) hN) (fun p _ => by simp only [w825061, w983728]; omega)
  | d + 1, hN => w951363 (N := N) (f := w825061 N (N - 2 - d) (N - 1)) _ (w627703 (N := N) d (by omega)) ⟨N - 2 - (d + 1), by omega⟩
      (fun p hp => by rw [w326916]; simp only [w424468]; simp only [Fin.val_mk, w825061]; omega)

theorem w163347 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    v375591 (C N) (fun j : Fin N => w825061 N a (N - 1 - d) j.val)
  | 0, hN => w997132 _ (w627703 (N := N) (N - 2 - a) (by omega)) (fun p _ => by simp only [w825061, w983728]; omega)
  | d + 1, hN => w951363 (N := N) (f := w825061 N a (N - 1 - d)) _ (w163347 (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [w326916]; simp only [w424468]; simp only [Fin.val_mk, w825061]; omega)

theorem w393247 {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N →
    v375591 (C N) (fun j : Fin N => w825061 N (N - 1 - d) (N - 1 - d) j.val)
  | 0, hN => w997132 _ (w278146 (C N) (N - 1) (by omega)) (fun p _ => by simp only [w825061, w983728]; omega)
  | d + 1, hN => w951363 (N := N) (f := w825061 N (N - 1 - d) (N - 1 - d)) _ (w393247 (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [w326916]; simp only [w424468]; simp only [Fin.val_mk, w825061]; omega)

theorem w807263 {N : ℕ} (a b : ℕ) (ha : a + 1 ≤ N) (hb : b + 1 ≤ N) :
    v375591 (C N) (fun j : Fin N => w825061 N a b j.val) := by
  rcases lt_trichotomy a b with h | h | h
  · exact w997132 _ (w163347 (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [w825061, w983728]; omega)
  · subst h
    exact w997132 _ (w393247 (N := N) (N - 1 - a) (by omega)) (fun p _ => by simp only [w825061, w983728]; omega)
  · exact w997132 _ (w163347 (N := N) b (N - 1 - a) (by omega)) (fun p _ => by simp only [w825061, w983728]; omega)

theorem w652996 (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (w989108 : ∀ μ ∈ 𝓜, w301072 (C N) μ) :
    Ab (C N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [C_transpose]
    intro v w573381
    obtain ⟨_, hd⟩ := w142457 w573381
    have := hd 0 hN
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [w665660, abs_le]; simpa using this
  · intro μ hμ m m' hm hm'
    have hM := w989108 μ hμ
    have use : ∀ f : ℕ → ℤ, v375591 (C N) (fun j : Fin N => f j.val) →
        (m - m' = (fun j : Fin N => f j.val) ∨ m - m' = -(fun j : Fin N => f j.val)) → (m - m') ⬝ᵥ μ ≤ 1 := by
      intro f hf h
      rcases h with h | h
      · rw [h]; exact (le_abs_self _).trans (hM _ hf)
      · rw [h, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ hf)
    have zero : m - m' = 0 → (m - m') ⬝ᵥ μ ≤ 1 := fun h => by rw [h, zero_dotProduct]; norm_num
    have ex : ∀ f : ℕ → ℤ, (∀ p, p < N → w936323 m p - w936323 m' p = f p) → m - m' = fun j : Fin N => f j.val := by
      intro f hf; funext j; rw [Pi.sub_apply, w698421 m, w698421 m', hf _ j.isLt]
    have w109001 : ∀ f : ℕ → ℤ, (∀ p, p < N → w936323 m p - w936323 m' p = -f p) →
        m - m' = -(fun j : Fin N => f j.val) := by
      intro f hf; funext j; rw [Pi.sub_apply, Pi.neg_apply, w698421 m, w698421 m', hf _ j.isLt]
    rcases w750993 hN hm with ⟨a, ha, hx⟩ | ⟨a, ha, hx⟩ <;>
      rcases w750993 hN hm' with ⟨b, hb, hx'⟩ | ⟨b, hb, hx'⟩
    · rcases lt_trichotomy b a with h | h | h
      · exact use _ (w498169 b a h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold w044865; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, w698421 m, w698421 m', hx, hx']; simp)
      · exact use _ (w498169 a b h (by omega)) (Or.inr (w109001 _ fun p _ => by rw [hx, hx']; unfold w044865; omega))
    · exact use _ (w807263 b a hb ha) (Or.inr (w109001 _ fun p _ => by rw [hx, hx']; unfold w825061; omega))
    · exact use _ (w807263 a b ha hb) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold w825061; omega))
    · rcases lt_trichotomy a b with h | h | h
      · exact use _ (w498169 a b h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold w044865; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, w698421 m, w698421 m', hx, hx']; simp)
      · exact use _ (w498169 b a h (by omega)) (Or.inr (w109001 _ fun p _ => by rw [hx, hx']; unfold w044865; omega))

end w753229

section w000512
open CartanMatrix

theorem w662765 {N : ℕ} (v w : Fin N → ℤ) (p : ℕ) : w936323 (v - w) p = w936323 v p - w936323 w p := by
  unfold w936323; split_ifs <;> simp

def w875506 (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ w537118 w582664 : ℤ, a < N ∧ b < N ∧ (w537118 = 1 ∨ w537118 = -1) ∧
  (w582664 = 1 ∨ w582664 = -1) ∧ (a ≠ b ∨ w537118 = w582664) ∧ ∀ p, y p = if p + 1 < N then
    (if a ≤ p then w537118 else 0) + (if b ≤ p then w582664 else 0) else if p + 1 = N then (w537118 + w582664) / 2 else 0

theorem w618375 {N : ℕ} {y : ℕ → ℤ} (h : w875506 N y) (k : ℕ) (hk : k < N) :
    w875506 N (fun p => y p - if p = k then 2 * y k - (if 0 < k then y (k - 1) else 0)
      - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)) else 0) := by
  obtain ⟨a, b, w537118, w582664, ha, hb, hsa, w718680, hab, hy⟩ := h
  have w253539 := hy k; have w223984 := hy (k - 1); have y2 := hy (k + 1)
  have w169351 : ∀ c : ℕ, ∃ c', (c = k ∧ c' = k + 1) ∨ (c = k + 1 ∧ c' = k) ∨ (c ≠ k ∧ c ≠ k + 1 ∧ c' = c) := by
    intro c
    by_cases h1 : c = k
    · exact ⟨k + 1, Or.inl ⟨h1, rfl⟩⟩
    by_cases h2 : c = k + 1
    · exact ⟨k, Or.inr (Or.inl ⟨h2, rfl⟩)⟩
    exact ⟨c, Or.inr (Or.inr ⟨h1, h2, rfl⟩)⟩
  have w571971 : ∀ (c : ℕ) (s : ℤ), ∃ s' : ℤ, (c = k ∧ s' = -s) ∨ (c ≠ k ∧ s' = s) := by
    intro c s
    by_cases h1 : c = k
    · exact ⟨-s, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨s, Or.inr ⟨h1, rfl⟩⟩
  by_cases w578897 : k + 1 < N
  · obtain ⟨a', ha'⟩ := w169351 a
    obtain ⟨b', hb'⟩ := w169351 b
    refine ⟨a', b', w537118, w582664, by omega, by omega, hsa, w718680, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega
  · obtain ⟨sa', w861954⟩ := w571971 a w537118
    obtain ⟨w439038, w267618⟩ := w571971 b w582664
    refine ⟨a, b, sa', w439038, ha, hb, by omega, by omega, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega

theorem w484175 {N : ℕ} {v : Fin N → ℤ} (h : v375591 (C N) v) : w875506 N (w936323 v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    have e : ∀ q, w936323 (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
      intro q; unfold w936323
      by_cases h1 : q < N
      · simp [h1, Pi.single_apply, Fin.ext_iff]
      · simp only [h1, dite_false]; rw [if_neg (by omega)]
    by_cases h1 : i.val + 1 < N
    · exact ⟨i.val, i.val + 1, 1, -1, by omega, h1, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
    · exact ⟨i.val, i.val, 1, 1, by omega, by omega, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
  | s m k hm ih =>
    have e1 : C N i - m ᵥ* C N = (Pi.single i 1 - m) ᵥ* C N := by rw [sub_vecMul, w688937]
    rw [e1, ← sub_sub]
    have := w618375 ih k.val k.isLt
    convert this using 1; funext p; rw [w330556, w326916]

def w910500 (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, 0 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem w864166 {N : ℕ} {y : ℕ → ℤ} (h : w910500 N y) (k : ℕ) (hk : k < N) :
    w910500 N (fun p => y p + if p = k then ((if k + 1 = N then 1 else 0) - (2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1))) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases w578897 : p + 1 < N
      · have h3 := hd (p + 1) w578897
        simp only [Nat.add_sub_cancel, show 0 < p + 1 from by omega, if_true] at h3
        split_ifs at h2 ⊢ <;> omega
      · have h4 := hz (p + 1) (by omega)
        rw [h4]; split_ifs at h2 ⊢ <;> omega
    by_cases c2 : p = k + 1
    · subst c2
      simp only [Nat.add_sub_cancel, show 0 < k + 1 from by omega, if_true]
      split_ifs at h2 ⊢ <;> omega
    · have h1 := hd p hp
      rw [if_neg c1]
      by_cases c0 : 0 < p
      · rw [if_pos c0, if_neg (show p - 1 ≠ k by omega)]; rw [if_pos c0] at h1; omega
      · rw [if_neg c0]; rw [if_neg c0] at h1; omega

theorem w886561 {N : ℕ} {m : Fin N → ℤ}
    (h : w038703 (B N) (fun j : Fin N => if j.val + 1 = N then 1 else 0) m) : w910500 N (w936323 m) := by
  induction h with
  | z => exact ⟨fun p _ => by simp [w936323], fun p _ => by simp [w936323]⟩
  | s m k hm ih =>
    have := w864166 ih k.val k.isLt
    convert this using 1; funext p
    simp only [w909652, Pi.sub_apply, w872194]

def w884530 (N a b p : ℕ) : ℤ := w044865 a N p + w044865 b N p

theorem w610230 {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N → v375591 (B N) (fun j : Fin N => w044865 (N - 1 - d) N j.val)
  | 0, hN => w997132 _ (w278146 (B N) (N - 1) (by omega)) (fun p _ => by simp only [w983728, w044865]; omega)
  | d + 1, hN => w951363 (N := N) (f := w044865 (N - 1 - d) N) _ (w610230 (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [w872194]; simp only [w424468]; simp only [Fin.val_mk, w044865]; omega)

theorem w920244 {N : ℕ} (i : ℕ) (hi : i < N) : v375591 (B N) (fun j : Fin N => w044865 i N j.val) :=
  w997132 _ (w610230 (N := N) (N - 1 - i) (by omega)) (fun p _ => by simp only [w044865]; omega)

theorem w414013 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → v375591 (B N) (fun j : Fin N => w044865 a (a + 1 + d) j.val)
  | 0, hN => w997132 _ (w278146 (B N) a (by omega)) (fun p _ => by simp only [w983728, w044865]; omega)
  | d + 1, hN => w951363 (N := N) (f := w044865 a (a + 1 + d)) _ (w414013 (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [w872194]; simp only [w424468]; simp only [Fin.val_mk, w044865]; omega)

theorem w089696 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) : v375591 (B N) (fun j : Fin N => w044865 a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact w414013 a d (by omega)

theorem w045801 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → v375591 (B N) (fun j : Fin N => w884530 N a (N - 1 - d) j.val)
  | 0, hN => w951363 (N := N) (f := w044865 a (N - 1)) _ (w089696 (N := N) a (N - 1) (by omega) (by omega)) ⟨N - 1, by omega⟩
      (fun p hp => by rw [w872194]; simp only [w424468]; simp only [Fin.val_mk, w044865, w884530]; omega)
  | d + 1, hN => w951363 (N := N) (f := w884530 N a (N - 1 - d)) _ (w045801 (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [w872194]; simp only [w424468]; simp only [Fin.val_mk, w044865, w884530]; omega)

theorem w602788 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b < N) : v375591 (B N) (fun j : Fin N => w884530 N a b j.val) :=
  w997132 _ (w045801 (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [w884530, w044865]; omega)

theorem w258249 (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (w989108 : ∀ μ ∈ 𝓜, w301072 (B N) μ) :
    Ab (B N) 𝓜 := by
  refine ⟨fun j => if j.val + 1 = N then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨N - 1, by omega⟩; simp [show N - 1 + 1 = N by omega] at this
  · rw [B_transpose]
    intro v w573381
    obtain ⟨a, b, w537118, w582664, ha, hb, hsa, w718680, hab, hy⟩ := w484175 w573381
    have e : v ⬝ᵥ (fun j : Fin N => if j.val + 1 = N then (1 : ℤ) else 0) = w936323 v (N - 1) := by
      rw [← w665660]
      simp only [dotProduct, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := j.isLt
      by_cases h : j.val + 1 = N
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    rw [e, hy, abs_le]; omega
  · intro μ hμ m m' hm hm'
    have hM := w989108 μ hμ
    set F : ℕ → ℤ := fun i => (fun j : Fin N => w044865 i N j.val) ⬝ᵥ μ with w517647
    have hE : ∀ i, i < N → |F i| ≤ 1 := fun i hi => hM _ (w920244 i hi)
    have hD : ∀ i j, i < j → j < N → |F i - F j| ≤ 1 := by
      intro i j hij hj
      have e : F i - F j = (fun q : Fin N => w044865 i j q.val) ⬝ᵥ μ := by
        simp only [w517647]; rw [← sub_dotProduct]; congr 1; funext q
        have := q.isLt; simp only [Pi.sub_apply, w044865]; omega
      rw [e]; exact hM _ (w089696 i j hij (by omega))
    have hP : ∀ i j, i < j → j < N → |F i + F j| ≤ 1 := by
      intro i j hij hj
      have e : F i + F j = (fun q : Fin N => w884530 N i j q.val) ⬝ᵥ μ := by
        simp only [w517647]; rw [← add_dotProduct]; rfl
      rw [e]; exact hM _ (w602788 i j hij hj)
    have w512847 : ∀ p, N ≤ p → F p = 0 := by
      intro p hp
      have e : (fun q : Fin N => w044865 p N q.val) = 0 := by
        funext q; have := q.isLt; simp only [Pi.zero_apply, w044865]; omega
      simp only [w517647]; rw [e, zero_dotProduct]
    have hμ' : ∀ j : Fin N, μ j = F j.val - F (j.val + 1) := by
      intro j
      have e : (fun q : Fin N => w044865 j.val N q.val) - (fun q : Fin N => w044865 (j.val + 1) N q.val) = Pi.single j 1 := by
        funext q; have := q.isLt; have := j.isLt
        simp only [Pi.sub_apply, w044865, Pi.single_apply, Fin.ext_iff]; omega
      simp only [w517647]; rw [← sub_dotProduct, e, single_dotProduct, one_mul]
    obtain ⟨_, hd⟩ := w886561 hm
    obtain ⟨_, hd'⟩ := w886561 hm'
    by_cases w264725 : ∀ i, i < N → F i = 0
    · have e : μ = 0 := by
        funext j; rw [hμ' j, w264725 j.val j.isLt]
        by_cases h : j.val + 1 < N
        · rw [w264725 _ h]; simp
        · rw [w512847 _ (by omega)]; simp
      rw [e, dotProduct_zero]; norm_num
    · push_neg at w264725
      obtain ⟨i0, w802658, w713276⟩ := w264725
      have hε : F i0 = 1 ∨ F i0 = -1 := by have := hE i0 w802658; rw [abs_le] at this; omega
      have w222182 : ∀ j, j < N → j ≠ i0 → F j = 0 := by
        intro j hj hji
        rcases lt_or_gt_of_ne hji with h | h
        · have h1 := hD j i0 h w802658; have h2 := hP j i0 h w802658; rw [abs_le] at h1 h2; omega
        · have h1 := hD i0 j h hj; have h2 := hP i0 j h hj; rw [abs_le] at h1 h2; omega
      have w599514 : ∀ p, F p = if p = i0 then F i0 else 0 := by
        intro p
        by_cases hp : p < N
        · by_cases h : p = i0
          · subst h; simp
          · rw [if_neg h]; exact w222182 p hp h
        · rw [w512847 p (by omega), if_neg (by omega)]
      have w421773 : μ = fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0) := by
        funext j; rw [hμ' j, w599514 j.val, w599514 (j.val + 1)]
      have key : (m - m') ⬝ᵥ (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
          = F i0 * (w936323 (m - m') i0 - (if 0 < i0 then w936323 (m - m') (i0 - 1) else 0)) := by
        have t1 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val = i0 then F i0 else 0) = F i0 * w936323 (m - m') i0 := by
          simp only [dotProduct, mul_ite, mul_zero]
          rw [← w665660, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        have t2 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0)
            = F i0 * (if 0 < i0 then w936323 (m - m') (i0 - 1) else 0) := by
          simp only [dotProduct, mul_ite, mul_zero]
          by_cases h0 : 0 < i0
          · rw [if_pos h0, ← w665660, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by
              by_cases h : j.val + 1 = i0
              · rw [if_pos h, if_pos (by omega)]; ring
              · rw [if_neg h, if_neg (by omega), mul_zero]
          · simp only [h0, if_false, mul_zero]
            exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
        have e : (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
            = (fun j : Fin N => if j.val = i0 then F i0 else 0) - (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0) := rfl
        rw [e, dotProduct_sub, t1, t2]; ring
      have a1 := hd i0 w802658
      have a2 := hd' i0 w802658
      rw [w421773, key, w662765, w662765]
      rcases hε with h | h <;> rw [h] <;> omega

end w000512

section w460184
open CartanMatrix

theorem w593200 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {μ : ι → ℤ}
    (h : w301072 M μ) (k : ι) : w301072 M (μ - μ k • fun j => M j k) := by
  intro v w573381
  have h1 := h _ (w910306 w573381 k)
  have e : (v - Pi.single k ((v ᵥ* M) k)) ⬝ᵥ μ = v ⬝ᵥ (μ - μ k • fun j => M j k) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, single_dotProduct, smul_eq_mul, vecMul]
    ring
  rwa [e] at h1

theorem w411196 (μ : Fin 8 → ℤ) (h : w301072 E₈ μ) : μ = 0 := by
  have w582664 : ∀ μ : Fin 8 → ℤ, w301072 E₈ μ → ∀ i, |μ i| ≤ 1 := fun μ h i => by
    simpa [single_dotProduct] using h _ (w676837 E₈ i)
  have hθ : v375591 E₈ ![2, 3, 4, 6, 5, 4, 3, 2] := ⟨0, ![-1, -3, -4, -6, -5, -4, -3, -2], w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w378837 (w038703.z) 2 ![0, 0, -1, 0, 0, 0, 0, 0] (by decide)) 3 ![0, 0, -1, -1, 0, 0, 0, 0] (by decide)) 1 ![0, -1, -1, -1, 0, 0, 0, 0] (by decide)) 4 ![0, -1, -1, -1, -1, 0, 0, 0] (by decide)) 3 ![0, -1, -1, -2, -1, 0, 0, 0] (by decide)) 2 ![0, -1, -2, -2, -1, 0, 0, 0] (by decide)) 5 ![0, -1, -2, -2, -1, -1, 0, 0] (by decide)) 4 ![0, -1, -2, -2, -2, -1, 0, 0] (by decide)) 3 ![0, -1, -2, -3, -2, -1, 0, 0] (by decide)) 1 ![0, -2, -2, -3, -2, -1, 0, 0] (by decide)) 6 ![0, -2, -2, -3, -2, -1, -1, 0] (by decide)) 5 ![0, -2, -2, -3, -2, -2, -1, 0] (by decide)) 4 ![0, -2, -2, -3, -3, -2, -1, 0] (by decide)) 3 ![0, -2, -2, -4, -3, -2, -1, 0] (by decide)) 2 ![0, -2, -3, -4, -3, -2, -1, 0] (by decide)) 0 ![-1, -2, -3, -4, -3, -2, -1, 0] (by decide)) 7 ![-1, -2, -3, -4, -3, -2, -1, -1] (by decide)) 6 ![-1, -2, -3, -4, -3, -2, -2, -1] (by decide)) 5 ![-1, -2, -3, -4, -3, -3, -2, -1] (by decide)) 4 ![-1, -2, -3, -4, -4, -3, -2, -1] (by decide)) 3 ![-1, -2, -3, -5, -4, -3, -2, -1] (by decide)) 1 ![-1, -3, -3, -5, -4, -3, -2, -1] (by decide)) 2 ![-1, -3, -4, -5, -4, -3, -2, -1] (by decide)) 3 ![-1, -3, -4, -6, -4, -3, -2, -1] (by decide)) 4 ![-1, -3, -4, -6, -5, -3, -2, -1] (by decide)) 5 ![-1, -3, -4, -6, -5, -4, -2, -1] (by decide)) 6 ![-1, -3, -4, -6, -5, -4, -3, -1] (by decide)) 7 ![-1, -3, -4, -6, -5, -4, -3, -2] (by decide), by decide⟩
  have hw : ∀ k : Fin 8, (![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ fun j => E₈ j k) = 1 := by decide
  have bound : ∀ μ : Fin 8 → ℤ, w301072 E₈ μ → ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ 620 := by
    intro μ hμ
    have := w582664 μ hμ
    have t0 := this 0; have t1 := this 1; have t2 := this 2; have w823203 := this 3
    have w748634 := this 4; have w874698 := this 5; have w673434 := this 6; have w105799 := this 7
    rw [abs_le] at t0 t1 t2 w823203 w748634 w874698 w673434 w105799
    simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    omega
  have step : ∀ μ : Fin 8 → ℤ, w301072 E₈ μ → μ ≠ 0 → ∃ μ' : Fin 8 → ℤ, w301072 E₈ μ' ∧ μ' ≠ 0 ∧
      ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ' = ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ + 1 := by
    intro μ hμ w713276
    by_cases hdom : ∀ k, 0 ≤ μ k
    · exfalso
      obtain ⟨k, hk⟩ := Function.ne_iff.mp w713276
      have r := hμ _ hθ
      have := w582664 μ hμ
      have t0 := this 0; have t1 := this 1; have t2 := this 2; have w823203 := this 3
      have w748634 := this 4; have w874698 := this 5; have w673434 := this 6; have w105799 := this 7
      have d0 := hdom 0; have d1 := hdom 1; have d2 := hdom 2; have d3 := hdom 3
      have w485701 := hdom 4; have w531433 := hdom 5; have w644158 := hdom 6; have w933416 := hdom 7
      rw [abs_le] at t0 t1 t2 w823203 w748634 w874698 w673434 w105799 r
      simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero] at r
      simp at r
      fin_cases k <;> simp at hk <;> omega
    · push_neg at hdom
      obtain ⟨k, hk⟩ := hdom
      have w578897 := w582664 μ hμ k
      rw [abs_le] at w578897
      refine ⟨μ - μ k • fun j => E₈ j k, w593200 hμ k, ?_, ?_⟩
      · intro h0
        have h1 := congrFun h0 k
        have h2 : E₈ k k = 2 := E_diag 8 k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, Pi.zero_apply] at h1
        omega
      · rw [dotProduct_sub, dotProduct_smul, hw k, smul_eq_mul]; omega
  have key : ∀ d : ℕ, ∀ μ : Fin 8 → ℤ, w301072 E₈ μ → μ ≠ 0 →
      620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ d → False := by
    intro d
    induction d with
    | zero =>
      intro μ hμ w713276 hd
      obtain ⟨μ', h1, _, h3⟩ := step μ hμ w713276
      have := bound μ' h1
      omega
    | succ d ih =>
      intro μ hμ w713276 hd
      obtain ⟨μ', h1, h2, h3⟩ := step μ hμ w713276
      exact ih μ' h1 h2 (by push_cast at hd ⊢; omega)
  by_contra w713276
  exact key (620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ).toNat μ h w713276 (Int.self_le_toNat _)

end w460184

section w355979
open CartanMatrix

theorem w745659 (hD : w318776)
    (hB : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, w301072 (B N) μ) → Ab (B N) 𝓜)
    (hC : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, w301072 (C N) μ) → Ab (C N) 𝓜) : w832049 := by
  intro r M 𝓜 hM w989108 ⟨w310890, hμ0, w713276⟩
  cases r with
  | zero => exact absurd (funext fun i => i.elim0) w713276
  | succ k =>
    have pull : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        ∀ a b, X (e a) (e b) = M a b := by
      intro s X e he a b; subst he; simp [reindex_apply]
    have push : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s),
        (∀ a b, X (e a) (e b) = M a b) → ∀ μ, w301072 M μ → w301072 X (μ ∘ e.symm) := by
      intro s X e hX μ hμ
      exact w398672 (M := X) (X := M) e.symm (fun a b => by rw [← hX (e.symm a) (e.symm b)]; simp) hμ
    have w085426 : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ 𝓝 : Set (Fin s → ℤ), (∀ μ ∈ 𝓝, w301072 X μ) → Ab X 𝓝) → Ab M 𝓜 := by
      intro s X e he hX
      have hX' := pull X e he
      exact w558767 e hX' (𝓝 := (fun μ => μ ∘ e.symm) '' 𝓜) (fun μ hμ => ⟨μ, hμ, rfl⟩)
        (hX _ (by rintro _ ⟨μ, hμ, rfl⟩; exact push X e hX' μ (w989108 μ hμ)))
    have w819849 : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ μ, w301072 X μ → μ = 0) → False := by
      intro s X e he hX
      apply w713276
      have h0 := hX _ (push X e (pull X e he) w310890 (w989108 w310890 hμ0))
      funext a; simpa using congrFun h0 (e a)
    rcases hD k M hM with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨h3, e, he⟩ | w911673 | h7 | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
    · exact Or.inl (w085426 _ e he (w137187 _ (by omega)))
    · exact Or.inl (w085426 _ e he (hB _ (by omega)))
    · exact Or.inl (w085426 _ e he (hC _ (by omega)))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, e, he⟩))
    · exact Or.inr (Or.inl w911673)
    · exact Or.inr (Or.inr (Or.inl h7))
    · exact (w819849 _ e he w411196).elim
    · exact (w819849 _ e he w285171).elim
    · exact (w819849 _ e he w327521).elim

theorem w277719 (hD : w318776) : w832049 := w745659 hD w258249 w652996

theorem w780238 : w832049 := w277719 w581521.LT.w144260

end w355979

end w581521.Lie
