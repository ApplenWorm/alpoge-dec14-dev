import P.M08914

namespace w595962

open w242173.K Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : w312489 g}

theorem w971137.v122109 : w971137 1 (1 : Matrix (w414299 g) (w414299 g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem w971137.mul {c d : ℂ} {A B : Matrix (w414299 g) (w414299 g) ℂ} (hA : w971137 c A)
    (hB : w971137 d B) : w971137 (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, w512847⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, w512847, hZ']

private theorem w133725 (h : w421579 Ω) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g))
    (B : Matrix (w414299 g) (w414299 g) ℂ) (t : w414299 g) : (w393588 e Ω z b ᵥ* B) t =
      ∑' l, (w485562 e (w356441 b l) ᵥ* B) t * (ex (2 * (w356441 b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [w393588, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ => (w615349 h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, w485562 e (w356441 b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem w402069 (h : w421579 Ω) (z : Fin g → ℂ) (a : V (Fin g)) : ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    w971137 1 B ∧ ∀ b, w393588 false Ω 0 b = w393588 false Ω 0 b ᵥ* B ∧
      w393588 true Ω (z + w443008 Ω a) b = (d * ex (sym b a)) • w393588 true Ω z (a + b) ᵥ* B := by
  let α := w040329 a.1
  let B : Matrix (w414299 g) (w414299 g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, w485562 false x ᵥ* B = w485562 false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, w485562, one_apply]
  have h₂ : ∀ x, w485562 true (α + x) ᵥ* B = w485562 true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, w485562]
    · simp [B, vecMul, dotProduct, w485562, one_apply]
    · simp [B, vecMul, dotProduct, w485562, one_apply, mul_sub]
      ring
  refine ⟨ex (-(α ⬝ᵥ w443008 Ω a) - 2 * (α ⬝ᵥ z)), B, w384488 _, ⟨_, _, _, _, rfl, by simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [w133725 h, h₁, w393588]
  · rw [Pi.smul_apply, w133725 h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : w356441 (a + b) l = α + w356441 b l := funext fun i => by simp [w356441, w040329, α]; ring
    have e₂ : ex (2 * (w356441 b l ⬝ᵥ (z + w443008 Ω a))) = ex (-(α ⬝ᵥ w443008 Ω a) - 2 * (α ⬝ᵥ z)) *
        ex (2 * ((α + w356441 b l) ⬝ᵥ z)) * (ex (α ⬝ᵥ w443008 Ω a) * ex (2 * (w356441 b l ⬝ᵥ w443008 Ω a))) := by
      simp only [← w340837, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(w485562 true (w356441 b l) t * ex (-(α ⬝ᵥ w443008 Ω a) - 2 * (α ⬝ᵥ z)) *
      ex (2 * ((α + w356441 b l) ⬝ᵥ z)))) * w891065 h.1 b a l

theorem v818345.w643928.w417150 {W : Matrix (Fin g) (Fin g) ℂ} {T : v818345 (Fin g)} {κ : ℂ}
    (h : T.w643928 Ω W κ) (w976298 : w421579 Ω) (hW : w421579 W) : ∃ B, w971137 κ B ∧ ∀ e c, w393588 e Ω 0 c =
      (κ * ex (sym (v422919 2 T.w755921) (T.map c))) • w393588 e W 0 (T.map c + v422919 2 T.w755921) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, w512847, hq⟩ := w589939 A
  choose δ hδ using h.w499906 w976298 hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [w512847, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, w421579 U → ∀ b, ∑' l, term U b l = w385834 U b := fun hU b => by
    simp [← w722466 hU.1, w197430]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, w393588, w485562, w340790, null w976298, null hW, h.2.2 c, v159054, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, w393588, w485562]
    · simpa [vecMul, dotProduct, w393588, w485562, w340790, w197430] using h.w625662 w976298 hW hper c j
  · have s₁ := (w877232 hW.2 (T.map c + v422919 2 T.w755921) []).of_norm.mul_left (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : w574215 g) _ =>
      (w877232 hW.2 (T.map c + v422919 2 T.w755921) [q.1.1, q.1.2]).of_norm.mul_left (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [w133725 hW]
    simp only [w393588, w485562, dotProduct_zero, mul_zero, w340790, one_mul, e₁, ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, w485562]

end w595962
