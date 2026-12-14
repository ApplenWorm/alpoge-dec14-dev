import P.M04187
import P.M67967
import P.M65979

noncomputable section
namespace w439130.V.w121505
open MvPolynomial NumberField Module w439130.V.w618655 w439130.V.v817492
open w351061 (ht)
open w439130.v262029.w988133.v645707.w842788 (w188650 w016201 w830282 w943546 w211533
  w946986 w552000)
open Fintype (card)

namespace w166415

theorem w636111 (F : Type) [Field F] [NumberField F] (q : ℚ) : ht (algebraMap ℚ F q) = ht q := by
  rw [w387988.w428660]

theorem w766420 {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (K : Type) [Field K] [Algebra ℚ K] (h : 𝒮.v225906 ρ c e) : 𝒮.v225906 ρ (algebraMap ℚ K ∘ c) e := by
  intro S' _ _ t ϑ hreg
  letI : Algebra ℚ S' := ((algebraMap K S').comp (algebraMap ℚ K)).toAlgebra
  exact h S' t ϑ hreg


theorem w509420 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    g * v734797.w429958 (G (G (G g))) (G (G (G g))) ^ G (G (G g)) ≤ 2 ^ G' g ∧
      G (G (G g)) ≤ 2 ^ G' g ∧ (G g + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ G' g ∧
      v734797.w429958 (G (G (G g))) (G (G (G g))) ^ 3 ≤ 2 ^ G' g := by
  have hK := w830282 h g m r s hs ha
  have w048693 : G g ≤ G (G g) := w016201 h.1 1 (G g)
  have w839725 : g ≤ G g := w016201 h.1 1 g
  have w417284 : 1 ≤ G g := by have := w188650 h.1 g; omega
  set M := G (G (G g))
  set w459056 := v734797.w429958 M M
  set N := w459056 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1)
  set K := (N + 2) ^ 6 * w459056 ^ 3 * (1 + G g ^ 2)
  have he1 : 1 ≤ w459056 := Nat.one_le_pow _ _ (by omega)
  have w579747 : N ≤ (N + 2) ^ 6 := le_trans (Nat.le_add_right N 2) (Nat.le_self_pow (by norm_num) _)
  have hp1 : 1 ≤ w459056 ^ 3 * (1 + G g ^ 2) := Nat.mul_pos (Nat.pow_pos he1) (by omega)
  have w076243 : N ≤ K := by
    have : (N + 2) ^ 6 ≤ (N + 2) ^ 6 * (w459056 ^ 3 * (1 + G g ^ 2)) := Nat.le_mul_of_pos_right _ hp1
    have e : K = (N + 2) ^ 6 * (w459056 ^ 3 * (1 + G g ^ 2)) := by simp only [K]; ring
    omega
  have w185869 : w459056 ^ 3 ≤ K := by
    have w911673 : 1 ≤ (N + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
    calc w459056 ^ 3 ≤ (N + 2) ^ 6 * w459056 ^ 3 := Nat.le_mul_of_pos_left _ w911673
      _ ≤ (N + 2) ^ 6 * w459056 ^ 3 * (1 + G g ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hKG : G g * K ≤ 2 ^ G' g := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left K 1)) hK
  have hK2 : K ≤ 2 ^ G' g := le_trans (Nat.le_mul_of_pos_left K w417284) hKG
  have hMN : M ≤ N := by simp only [N]; omega
  have w462571 : (G g + 1) ^ ((m + r) ^ s + 1) ≤ N := by
    have := Nat.pow_le_pow_left (show G g + 1 ≤ G (G g) + 1 by omega) ((m + r) ^ s + 1)
    simp only [N]; omega
  refine ⟨?_, by omega, by omega, by omega⟩
  calc g * w459056 ^ M ≤ G g * K := Nat.mul_le_mul w839725 (by simp only [N] at w076243; omega)
    _ ≤ 2 ^ G' g := hKG

end w166415

open w166415

theorem w507114 : w166415 := by
  intro _ hT hS a G G' w424931 w325820 w328628 w361248 F γ σ _ _ _ _ _ s r g e 𝒮 ρ c x ϑ hF ha w712974 w107972 hreg w734129
  have hG : ∀ b, b + 2 ≤ G b := w188650 w424931.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  set m := G (G (G g)) with hm
  have h1 : g ≤ G g := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h3 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have w120293 : 𝒮.v074912 ρ (G g) := w946986 𝒮 ρ h1 w712974
  obtain ⟨κ, _, V', w140350, hV'⟩ := w361248 γ σ s r g 𝒮 ρ e ha' w712974
  obtain ⟨ι, κ₂, _, _, Y, hι, w099323, hY⟩ := w328628 γ σ s r (G g) (G g) 𝒮 ρ hs ha le_rfl w120293
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have w418518 : card (γ ⊕ Bool) ≤ m := by
    have := w712974.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG g
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' w418518 (hι.trans h3)
    (fun i => w450958.w586498 (h2.trans h3) (w140350 i))
    (fun i => w450958.w903527 (w450958.w586498 h3 (w099323 i)) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, w537471, w890298⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, w741417, hw⟩ := w325820 γ σ Ω s r g 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha' w712974 hvalid w537471 (by rw [w890298]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ w741417 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  set c' : γ → F := algebraMap ℚ F ∘ c with w136706
  obtain ⟨y₀, hy₀⟩ := (hV' F x c' ϑ).2 ⟨w766420 𝒮 ρ c e F w107972, hreg, w734129⟩
  set Ω := AlgebraicClosure F
  rcases hT' Ω (algebraMap F Ω ∘ x) (algebraMap F Ω ∘ Sum.elim c' fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with w647923 | ⟨w119488, w635256⟩
  · left
    refine w211533 (w943546 w424931 g) ?_
    obtain ⟨H, hH, hb, hz⟩ := w647923
    refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have w050337 : v734797.w721449 Y (algebraMap F (AlgebraicClosure F) ∘ c') := by
    refine ⟨w119488, fun i => ?_⟩
    have := w635256 i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, _, w393202, w795580, w162114, w716559⟩ := hS γ ι κ₂ F m m Y c' (hι.trans h3)
    (fun i => w450958.w586498 h3 (w099323 i)) w050337
  have w613851 : algebraMap F E ∘ c' = algebraMap ℚ E ∘ c := by
    funext k
    simp [c']
  obtain ⟨z, q, t₀, w741417, hw, hzy, w566506⟩ := (hY E (algebraMap ℚ E ∘ c)).2 w393202 (by rw [← w613851]; exact w716559)
  obtain ⟨hb1, hb2, w924906, w604278⟩ := w509420 w424931 g (card σ) r s hs ha
  classical
  right
  refine ⟨E, inferInstance, inferInstance, G g, Finset.univ.image w393202, z, q, t₀, w741417, hw, ?_, ?_, w924906, ?_,
    fun b k => by simpa using hzy b k, fun b I l k α => by simpa using w566506 b I l k α⟩
  · rw [← Module.finrank_mul_finrank ℚ F E]
    exact le_trans (Nat.mul_le_mul hF w795580) hb1
  · exact (Finset.card_image_le).trans (by simpa using (hι.trans h3).trans hb2)
  · intro w hw'
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw'
    have hsum : ∑ j, ht (c' j) = ∑ j, ht (c j) := by
      simp only [c', Function.comp_apply, w636111]
    have h0 : 0 ≤ 1 + ∑ j, ht (c j) := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => w552000 (c j)
      linarith
    have w357737 : ((v734797.w429958 m m : ℕ) : ℝ) ^ 3 ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast w604278
    calc ht (w393202 l) ≤ (v734797.w429958 m m : ℝ) ^ 3 * (1 + ∑ j, ht (c' j)) := by exact_mod_cast w162114 l
      _ ≤ ((2 ^ G' g : ℕ) : ℝ) * (1 + ∑ j, ht (c j)) := by rw [hsum]; exact mul_le_mul_of_nonneg_right w357737 h0
      _ = 2 ^ G' g * (1 + ∑ k, ht (c k)) := by push_cast; rfl

end w439130.V.w121505
