module
public import P.M28601

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w049159
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492
open Fintype (card)

namespace w616200

theorem w814784 {ι : Type} {b b' : ℕ} {P : MvPolynomial ι ℤ} (h : b ≤ b') (hP : v992012 b P) : v992012 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem v190449 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (x : ℕ) : x ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc x ≤ a + x + 2 := by omega
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _

theorem w496146 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have hk : ∀ k z, z ≤ G^[k] z := by
    intro k z
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans ((v190449 hG _).trans_eq (Function.iterate_succ_apply' G k z).symm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hxy.trans (hk k y))

theorem w121140 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (x : ℕ) : 4 * x ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc 4 * x ≤ (a + x + 2) * (a + x + 2) := by nlinarith
    _ = (a + x + 2) ^ 2 := (sq _).symm
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by omega : 2 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

theorem w493852 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
    (s r n g : ℕ)
    (hs : s ≤ card σ) (ha : (card σ + r + 1) ^ (card σ + 1) ≤ a) (hn : n ≤ g) (hγ : card γ ≤ g) :
    card (w620880 γ σ s r n) ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  unfold w522146
  simp only [w620880, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_unit]
  have w205544 : card σ ≤ card σ + r := Nat.le_add_right _ _
  generalize card σ + r = p at *
  have hp : p + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hps : p ^ s ≤ a :=
    (Nat.pow_le_pow_left (Nat.le_succ p) s).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans ha)
  have hng : (n + 1) ^ p ^ s ≤ (g + 1) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hps)
  have w515705 : a + 1 ≤ a + g + 2 := by omega
  have hMg : g + 1 ≤ a + g + 2 := by omega
  have hM : 3 ≤ a + g + 2 := by omega
  generalize a + g + 2 = M at *
  have w715728 : (n + 1) ^ p ^ s ≤ M ^ a := hng.trans (Nat.pow_le_pow_left hMg a)
  calc card σ * card γ + (card σ * (p ^ s * (p * (n * (n + 1) ^ p ^ s))) + (s + 1))
      ≤ M * M + (M * (M * (M * (M * M ^ a))) + M) := by
        gcongr <;> omega
    _ ≤ M ^ (a + 4) + (M ^ (a + 4) + M ^ (a + 4)) := by
        gcongr
        · rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact le_of_eq (by ring)
        · exact Nat.le_self_pow (by omega) _
    _ ≤ M * M ^ (a + 4) := by linarith [Nat.mul_le_mul_right (M ^ (a + 4)) hM]
    _ = M ^ (a + 5) := by ring
    _ ≤ M ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by omega : a + 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

end w616200

open w616200 in
theorem w893559 : w414439 := by
  intro w727006 encoding spanning clause a G G' step γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hsize
  obtain ⟨hG, hG'⟩ := step
  have h13 : G g ≤ G^[3] g := w496146 hG (i := 1) (by norm_num) le_rfl
  have w358084 := w727006.2.2 γ (w620880 γ σ s r n) Bool
    (fun j S _ _ c u => cond j (𝒮.v703907 c (w452128 u) (w406770 u) ∧ 𝒮.v862333 c (w452128 u) (w406770 u) (w377315 u))
      (v437085 𝒮 ρ c n (w377315 u) (w326534 u))) (G^[3] g) (by
        rintro (_ | _)
        · exact clause a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize
        · exact w727006.1 _ _ _ _ _ h13 (spanning a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize))
  have hW := w727006.2.1 γ (w620880 γ σ s r n) _
    (fun S _ _ c u => 𝒮.v052466 ρ c n (w377315 u) (w326534 u) (w452128 u) (w406770 u)) _ (by
      intro S _ _ c u
      simp only [Bool.forall_bool, Bool.cond_true, Bool.cond_false]
      exact ⟨fun h => ⟨fun b I l k => ((encoding γ σ S s r n).1 u b I l k).1, h.2.1, h.2.2, h.1⟩,
        fun h => ⟨h.2.2.2, h.2.1, h.2.2.1⟩⟩)
    w358084
  obtain ⟨α, κ, _, _, Y, hα, hY, hiff⟩ := hW
  simp only [Fintype.card_bool] at hα hY
  have h3 : 3 * G^[3] g ≤ G' g := by
    have h4 : 4 * G^[3] g ≤ G^[4] g := by
      rw [Function.iterate_succ_apply']; exact w121140 hG _
    have w294286 : G^[4] g ≤ G^[9] g := w496146 hG (by norm_num) le_rfl
    have := hG' g
    omega
  have hcard : card (w620880 γ σ s r n) + card α ≤ G' g := by
    have h1 := w493852 hG γ σ s r n g hs ha hn hsize.1
    have h4 : 4 * G^[3] g ≤ G^[4] g := by
      rw [Function.iterate_succ_apply']; exact w121140 hG _
    have w294286 : G^[4] g ≤ G^[9] g := w496146 hG (by norm_num) le_rfl
    have := hG' g
    omega
  refine ⟨w620880 γ σ s r n ⊕ α, κ, inferInstance, inferInstance, Y, by rwa [Fintype.card_sum],
    fun i => w814784 (by omega) (hY i), fun S _ _ c => ⟨?_, ?_⟩⟩
  · rintro z q t₀ w741417 hw
    obtain ⟨u, rfl, rfl, rfl, rfl⟩ := (encoding γ σ S s r n).2 z q t₀ w741417 hw.1
    obtain ⟨w, hw⟩ := (hiff S c u).1 hw
    exact ⟨Sum.elim u w, hw⟩
  · intro y hy
    have hw := (hiff S c (y ∘ Sum.inl)).2 ⟨y ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩
    refine ⟨_, _, _, _, hw, fun b k => ⟨_, rfl⟩, fun b I l k e => ?_⟩
    exact Set.insert_subset_insert (Set.range_comp_subset_range _ _)
      (((encoding γ σ S s r n).1 (y ∘ Sum.inl) b I l k).2 e)

end w439130.v262029.w988133.v645707.w049159
