import P.M57774
import P.M82744

noncomputable section
namespace w439130.w611278.w960669
open w595962 w242173.K Matrix Complex w439130.V.w618655

def w519807 (g : ℕ) : ℕ := 2 * w595962.w493923 g + 64 * g ^ 3

namespace w993074

variable {g : ℕ}

def v863677 {N : ℕ} (b : w935068 g N) : w246527 g (2 * N) :=
  ⟨(fun i => ⟨2 * b.1 i, by have := (b.1 i).isLt; omega⟩, fun i => ⟨2 * b.2 i, by have := (b.2 i).isLt; omega⟩),
    fun i => ⟨even_two_mul _, even_two_mul _⟩⟩

theorem w196711 {N : ℕ} (s : Multiset (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (b : w935068 g N) : w970752 s (2 * N) Ω z (v863677 b).1 = w970752 s N Ω z b := by
  simp [w970752, v863677, mul_div_mul_left]

theorem w908476 (Ω : Matrix (Fin g) (Fin g) ℂ) (s u : Fin g → ℝ) :
    w210963 Ω s u = w745677 Ω (w040329 s) u := by
  rw [w210963, w745677, ex]
  congr 1
  have e : w040329 u = fun j => (u j : ℂ) := rfl
  rw [e]
  ring

theorem w351545 {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : w529675 (Fin g) N) (j : Fin g) :
    v902823 Ω (v749107 b) (fun x => (x j : ℂ)) = ex (-(w040329 (v749107 b).1 ⬝ᵥ w040329 (v749107 b).2)) * w970752 {j} N Ω 0 b := by
  rw [v902823, w233411, w970752, w909634]
  congr 1
  refine tsum_congr fun n => ?_
  have hu : (fun i => (v749107 b).1 i + ((1 : ℕ) : ℝ) * (n i : ℝ)) = fun i => (n i : ℝ) + ((b.1 i : ℕ) : ℝ) / N := by
    funext i
    simp only [v749107, Nat.cast_one, one_mul]
    ring
  have hz : (fun i => (0 : Fin g → ℂ) i + ((b.2 i : ℕ) : ℂ) / N) = w040329 (v749107 b).2 := by
    funext i
    simp [v749107, w040329]
  rw [hu, hz, w908476]
  congr 1
  simp [w223043]

theorem w879504 (a b : Fin g → ℝ) : ‖ex (-(w040329 a ⬝ᵥ w040329 b))‖ = 1 := by
  have : w040329 a ⬝ᵥ w040329 b = ((a ⬝ᵥ b : ℝ) : ℂ) := by simp [dotProduct, w040329]
  rw [this, ex, Complex.norm_exp]
  simp

theorem w585877 {Ω : Matrix (Fin g) (Fin g) ℂ} {N : ℕ} (h : v354052 Ω) (hN : w595962.w493923 g ≤ N) :
    ∃ I : Fin g → w529675 (Fin g) N, 1 / 2 * (1 / N : ℝ) ^ g *
      Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * w595962.w090844 Ω)) ≤
        ‖(of fun k j => v902823 Ω (v749107 (I k)) fun x => (x j : ℂ)).det‖ := by
  have N₂ : 2 ≤ N := le_trans (by
    have := (g + 2).factorial_pos
    have : 0 < 2 ^ g := by positivity
    rw [w595962.w493923, pow_add]
    nlinarith) hN
  have := NeZero.mk (show N ≠ 0 by omega)
  have N₃ : (2 : ℝ) ≤ N := by exact_mod_cast N₂
  have N₀ : (0 : ℝ) < N := by linarith
  let m : Fin g → Fin g → ℤ := fun k => Pi.single k 1
  let v : Fin g → Fin g → ℝ := fun k i => (m k i : ℝ) / N
  have w573381 : ∀ k i, |v k i| ≤ 2 / N := fun k i => by
    simp only [v, m, Pi.single_apply]
    rw [abs_div, abs_of_pos N₀]
    gcongr
    split_ifs <;> norm_num
  have hp : ∀ j : Fin g, w668776 fun x : Fin g → ℝ => (x j : ℂ) := fun j => w751397 (some j)
  choose c hc hc' using fun k => w484776 (NeZero.ne N) 0 (m k)
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at hc'
  let A : Matrix (w529675 (Fin g) N) (Fin g) ℂ := of fun b j => v902823 Ω (v749107 b) fun x => (x j : ℂ)
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin g → w529675 (Fin g) N => ‖(A.submatrix I id).det‖
  let γ := fun k => w210963 Ω 0 (v k)
  have γ₀ : ∀ k, γ k ≠ 0 := fun k => w384488 _
  let B : Matrix (Fin g) (Fin g) ℂ := of fun k j => (of c * A) k j / γ k
  let S : Matrix (Fin g) (Fin g) ℂ := of fun k j => (v k j : ℂ)
  have hS : ‖S.det‖ = (1 / N) ^ g := by
    have e : S = (1 / (N : ℂ)) • (1 : Matrix (Fin g) (Fin g) ℂ) := by
      ext k j
      rcases eq_or_ne k j with rfl | hkj
      · simp [S, v, m]
      · simp [S, v, m, hkj, hkj.symm, Matrix.one_apply, Pi.single_apply]
    rw [e, det_smul, det_one, mul_one, norm_pow, Fintype.card_fin]
    simp
  have hB := w486749 (A := S) (B := B) (δ := Real.exp (-((g + 2) * N))) (fun k j => by
      have := (w573381 k j).trans ((div_le_one N₀).2 N₃)
      simpa [S, Complex.norm_real] using this)
    (fun k j => by
      have e := h.w930849 hN (w573381 k) (hp j) 0
      rw [← hc' k Ω _ _ h.v834982 (hp j)] at e
      simp only [B, S, A, of_apply, mul_apply]
      rwa [div_sub' (γ₀ k), norm_div, div_le_iff₀ (norm_pos_iff.2 (γ₀ k)), mul_comm (γ k)])
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  simp only [Fintype.card_fin] at hB
  have hB' : 1 / 2 * (1 / N : ℝ) ^ g ≤ ‖B.det‖ := by
    have e₁ := w842779 hN
    have w762611 : (0 : ℝ) < N ^ g := pow_pos N₀ g
    have f₁ : (g.factorial : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ g)
    have f₂ : (2 : ℝ) ^ g ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ g)
    have f₃ : (g : ℝ) ≤ g + 1 := by linarith
    have hδ : 0 ≤ Real.exp (-((g + 2) * N)) := (Real.exp_pos _).le
    have f₄ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤
        (g + 1).factorial * ((g + 1) * 2 ^ (g + 1) * Real.exp (-((g + 2) * N))) := by gcongr
    have f₅ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤ 1 / 2 * (1 / N : ℝ) ^ g := by
      rw [_root_.one_div_pow, mul_one_div, le_div_iff₀ w762611]
      nlinarith [mul_le_mul_of_nonneg_right f₄ w762611.le]
    have e₂ := norm_sub_norm_le S.det B.det
    rw [norm_sub_rev, hS] at e₂
    linarith
  have hγ : Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * w595962.w090844 Ω)) ≤ ‖∏ k, γ k‖ := by
    simp only [norm_prod, γ, w083103, ← Real.exp_sum, Real.exp_le_exp]
    refine le_trans ?_ (Finset.sum_le_sum fun k _ =>
      neg_le_neg (mul_le_mul_of_nonneg_left (h.w822495 (w573381 k)) Real.pi_pos.le))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have e : (of c * A).det = (∏ k, γ k) * B.det := by
    rw [← det_mul_column]
    congr 1
    ext k j
    simp only [B, of_apply, mul_div_cancel₀ _ (γ₀ k)]
  have le := w561347 (of c) A hc hI (norm_nonneg _)
  rw [e, norm_mul, mul_comm] at le
  exact ⟨I, (mul_le_mul hB' hγ (Real.exp_pos _).le (norm_nonneg _)).trans le⟩

theorem w667346 {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (I : Fin g → w529675 (Fin g) N) :
    ‖(of fun k j => v902823 Ω (v749107 (I k)) fun x => (x j : ℂ)).det‖ = ‖w652013 N Ω I‖ := by
  have e : (of fun k j => v902823 Ω (v749107 (I k)) fun x => (x j : ℂ)) =
      of fun k j => ex (-(w040329 (v749107 (I k)).1 ⬝ᵥ w040329 (v749107 (I k)).2)) * (of fun k j => w970752 {j} N Ω 0 (I k)) k j := by
    ext k j
    simp only [of_apply, w351545]
  rw [e, det_mul_column, norm_mul, norm_prod, w652013]
  simp [w879504]

end w993074

theorem w121565 {G : ℕ → ℕ} (h : w767388 G) (g : ℕ) : w519807 g ≤ G^[50] g := by
  have h0 : g ≤ G^[2] g := h.w016201 2 g
  have h4 : 4 ≤ G^[2] g := le_trans (by norm_num) (h.w397981 g)
  have w008945 : 64 ≤ G^[2] g := le_trans (by norm_num) (h.w397981 g)
  have a₁ : g + 4 ≤ G^[3] g := h.v707039 h0 h4
  have a₂ : 2 ^ (g + 4) ≤ G^[4] g := h.w089393 a₁
  have b₁ : g + 2 ≤ G^[3] g := h.v707039 h0 (le_trans (by norm_num) h4)
  have b₂ : (g + 2).factorial ≤ G^[4] g := h.v435866 b₁
  have c₁ : w595962.w493923 g ≤ G^[5] g := h.v904578 a₂ b₂
  have c₂ : 2 * w595962.w493923 g ≤ G^[6] g := h.v904578 (h.up (le_trans (by norm_num) h4) (by norm_num)) c₁
  have d₁ : g ^ 3 ≤ G^[3] g := h.v049081 h0 (le_trans (by norm_num) h4)
  have d₂ : 64 * g ^ 3 ≤ G^[4] g := h.v904578 (h.up w008945 (by norm_num)) d₁
  have e₁ : w519807 g ≤ G^[7] g := h.v707039 c₂ (h.up d₂ (by norm_num))
  exact h.up e₁ (by norm_num)

open w993074 in
theorem w217659 : w993074 w519807 := by
  intro g M hM h4
  obtain ⟨N, rfl⟩ : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have hN : w595962.w493923 g ≤ N := by
    have : 2 * w595962.w493923 g ≤ 2 * N := le_trans (Nat.le_add_right _ _) hM
    omega
  have hN₀ : (0 : ℝ) < N := by
    have : 0 < w595962.w493923 g := by unfold w595962.w493923; positivity
    exact_mod_cast (show 0 < N by omega)
  refine ⟨1 / 2 * (1 / N : ℝ) ^ g, by positivity, fun Ω w976298 => ?_⟩
  obtain ⟨I, hI⟩ := w585877 w976298 hN
  refine ⟨fun k => v863677 (I k), le_trans ?_ (hI.trans_eq ?_)⟩
  · have hT : 0 ≤ w595962.w090844 Ω := Finset.sum_nonneg fun i _ => le_trans (by norm_num) (w976298.w524889 i)
    have hl : (64 : ℝ) * g ^ 3 ≤ w519807 g := by
      unfold w519807
      push_cast
      linarith [(by positivity : (0 : ℝ) ≤ 2 * (w595962.w493923 g : ℝ))]
    have hr : 4 * Real.pi * g * g ^ 2 / N ^ 2 ≤ (w519807 g : ℝ) / ((2 * N : ℕ) : ℝ) ^ 2 := by
      rw [show ((2 * N : ℕ) : ℝ) = 2 * N by push_cast; ring, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (N : ℝ)),
        mul_nonneg (sub_nonneg.2 Real.pi_le_four) (mul_nonneg (pow_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) 3)
          (sq_nonneg (N : ℝ)))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact mul_le_mul_of_nonneg_right hr hT
  · rw [w667346]
    simp only [w536392, w652013, Function.comp_apply, w196711]

end w439130.w611278.w960669
