import P.M34914
import P.M75496

namespace w595962

open w242173.K Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : w312489 g}

private theorem w689413 (h : (Ω.map im).PosDef) (b : V (Fin g)) (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g → ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (w356441 b l)).prod * (ex (2 * (w356441 b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := w531305 h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := w570533 b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖w356441 b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖ex (2 * (w356441 b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i, |(l i : ℝ)|) := by
    rw [← Real.exp_add, w929164, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
    gcongr
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, mul_assoc, Complex.norm_two]
    gcongr
  have h3 := (hK' l).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_pos _).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK W hW l) (by positivity))
  rw [norm_mul, norm_mul, add_mul, Real.exp_add]
  exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by positivity)).trans_eq
    (by ring)

private theorem w543953 (z : Fin g → ℂ) (b : w529675 (Fin g) M) : w304546 M Ω z b =
    w855666 b * ∑' l, ex (2 * (w356441 (v749107 b) l ⬝ᵥ z)) * term Ω (v749107 b) l := by
  rw [w304546, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = w356441 (v749107 b) l := by
    funext j; simp [w356441, v749107]
  have e' : 2 * (w356441 (v749107 b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) = w040329 (v749107 b).1 ⬝ᵥ w040329 (v749107 b).2 +
      2 * (w356441 (v749107 b) l ⬝ᵥ z) + (fun i => 2 * (l i : ℂ) + (v749107 b).1 i) ⬝ᵥ w040329 (v749107 b).2 := by
    simp only [dotProduct, w356441, w040329, v749107, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [w855666, term, ← w340837, ← w340837, ex]
  congr 1
  linear_combination Real.pi * I * e'

private theorem w401486 (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ)
    (b : w529675 (Fin g) M) : HasDerivAt (fun s : ℂ => w304546 M (Ω + s • D) (z + s • w) b)
      (w855666 b * (Real.pi * I * ∑' l, (w356441 (v749107 b) l ⬝ᵥ D *ᵥ w356441 (v749107 b) l + 2 * (w356441 (v749107 b) l ⬝ᵥ w)) *
        (ex (2 * (w356441 (v749107 b) l ⬝ᵥ z)) * term Ω (v749107 b) l))) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := w689413 h (v749107 b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) : ex (2 * (w356441 (v749107 b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D) (v749107 b) l =
      ex (s * (w356441 (v749107 b) l ⬝ᵥ D *ᵥ w356441 (v749107 b) l + 2 * (w356441 (v749107 b) l ⬝ᵥ w))) *
        (ex (2 * (w356441 (v749107 b) l ⬝ᵥ z)) * term Ω (v749107 b) l) := by
    simp only [term, ← w340837, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [w543953, e]
  refine (w057274 (lt_min one_pos (div_pos hε h0)) (w305819.mul_left K) fun l s hs => ?_).const_mul _
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ h0] at hs
  rw [← e]
  simpa only [List.map_nil, List.prod_nil, one_mul] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : Fin g × Fin g => ‖D p.1 p.2‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.2.le) (z + s • w)
    ((norm_add_le _ _).trans (by
      rw [norm_smul]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg w) hs.1.le) _)) l

private theorem w997418 (h : (Ω.map im).PosDef) (z : Fin g → ℂ) (b : w529675 (Fin g) M) (e : Bool)
    (p : w574215 g) : deriv (fun s : ℂ => w304546 M (Ω + s • w629181 p) z b) 0 / (2 * Real.pi * I) =
      w855666 b * w393588 e Ω z (v749107 b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ w629181 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [w629181, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (w401486 h (w629181 p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, w393588, w485562]
  field_simp

theorem w615349 (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (t : w414299 g) :
    Summable fun l => ‖w485562 e (w356441 b l) t * (ex (2 * (w356441 b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l => ‖(m.map (w356441 b l)).prod * (ex (2 * (w356441 b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := w689413 h b m ‖z‖
    exact (w305819.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [w485562, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [w485562, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [w485562]
    · simpa [w485562] using key [j]
  · simpa [w485562] using key [p.1.1, p.1.2]

theorem w457311 (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    w393588 e Ω z (b + w502884 l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (w502884 l)) • w393588 e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, w393588, w393588, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    w485562 e (w356441 b n) t * (ex (2 * (w356441 b n ⬝ᵥ z)) * term Ω b n)), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : w356441 (b + w502884 l) n = w356441 b (n + l.1) := by
    funext i; simp [w356441, w502884]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + w502884 l).1 i) ⬝ᵥ w040329 (b + w502884 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (w502884 l)) + (fun i => 2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ w040329 b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, w040329, w502884, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, w340837 _ (2 * _), w347996, mul_one,
    add_left_comm, w340837]
  ring

theorem w071254 (h : w421579 P.1) (b : w529675 (Fin g) M) :
    w899672 M P (.inl b) = w855666 b • w393588 false P.1 0 (v749107 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [w899672, w457676, w393588, w485562, w667951, w543953]
  · simp [w899672, w457676, w393588, w485562]
  · exact w997418 h.2 0 b false p

theorem w177509 (h : w421579 P.1) (b : w529675 (Fin g) M) :
    w899672 M P (.inr b) = w855666 b • w393588 true P.1 P.2 (v749107 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [w899672, w457676, w393588, w485562, w543953]
  · have h1 := (w401486 h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single, mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [w899672, w457676, Sum.elim_inr, h1, w393588, w485562, ite_true]
    field_simp
  · exact w997418 h.2 P.2 b true p

theorem w950240 (h : w421579 P.1) (b : w529675 (Fin g) M) (w : Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => w304546 M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, w899672 M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := w401486 h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (w615349 h.2 true P.2 (v749107 b) (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l, w356441 (v749107 b) l ⬝ᵥ w * (ex (2 * (w356441 (v749107 b) l ⬝ᵥ P.2)) * term P.1 (v749107 b) l) =
      ∑ j, w393588 true P.1 P.2 (v749107 b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [w485562, ite_true]; ring
  simp only [h3, w177509 h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end w595962
