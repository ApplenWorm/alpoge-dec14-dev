module

public import P.M37788
public import P.M87742
public import P.M52477
public import P.M69145
public import P.M45050
public import P.M69489
public import P.M25634
public import P.M79283

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open w113671 w958371

theorem w384383 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.w306712 F.p) - E.S.b F.w660904 (E.w306712 F.p) ≤
        E.S.b F.w362432 (E.w306712 (E.ℛ.w293067 F.w456816 F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  exact w801637

set_option maxHeartbeats 800000 in
theorem w530938 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    E.Z ^ (2 * k + 20) ≤ F.M → (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) →
      E.S.b F.w362432 (E.S.v885041 (E.v911147 F.σ F.r F.X)) -
          (Real.sqrt E.N₁)⁻¹ * w225675 F.w362432 * w225675 (E.v911147 F.σ F.r F.X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.w362432 (E.w306712 (E.ℛ.w293067 F.w456816 F.q F.X)) := by
  intro k
  obtain ⟨c1, h1⟩ := w384383 hH (2 * k + 21) (k + 3)
  obtain ⟨c2, h2⟩ := w413047 hH (2 * k + 21) (k + 3)
  obtain ⟨w915672, h3⟩ := w052802 hH (2 * k + 21) (k + 3)
  obtain ⟨w905775, h4⟩ := v779970 hH (k + 3)
  obtain ⟨w383179, h5⟩ := w785591 hH (2 * k + 21) (3 * k + 26)
  obtain ⟨w421463, w376869⟩ := w383319 hH (2 * k + 21) (2 * k + 18)
  obtain ⟨w858088, w004267⟩ := w264789.w221204 (L := L)
  obtain ⟨w564439, w754179⟩ := w776504 (L := L)
  obtain ⟨w670335, w206190⟩ := w696611 (L := L) (2 * k + 21)
  refine ⟨c1 + c2 + w915672 + w905775 + w383179 + w421463 + w858088 + w564439 + w670335, fun E hE F hM1 hM2 => ?_⟩
  have hO : ∀ c', c' ≤ c1 + c2 + w915672 + w905775 + w383179 + w421463 + w858088 + w564439 + w670335 → E.v364617 c' := fun c' h => hE.mono h
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w253622 : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := w253622.ne'
  have w806963 : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos w253622 n
  have w222497 : ∀ n : ℕ, 0 < (E.Z ^ n)⁻¹ := fun n => inv_pos.2 (w806963 n)
  have hβ : 0 < E.g.β := E.g.w751549
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ w253622).le
  have he0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := (mul_pos hβ (w222497 k)).le
  have w646646 : (0 : ℝ) < F.M := by have := F.w392930; positivity
  have w320062 : (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) := hM2
  obtain ⟨hX, hXs, -⟩ := (w250976 (E := F.X) (E' := fun ω k => F.w220291 k ω)).1 F.w405995
  obtain ⟨w123109, -⟩ := (w834876 (E := F.w220291)).1 hXs
  obtain ⟨w971534, w822780, -, -, w249014⟩ := w004267 E (hO w858088 (by omega)) F
  have w793224 : w225675 F.w362432 ≤ E.Z :=
    w113671.w986281 (w603083 _) w253622.le (w754179 E (hO w564439 (by omega)) F.m F.q F.y F.X w971534 hX)
  have w929205 : F.v990159 ^ 2 ≤ E.Z ^ 2 := w754179 E (hO w564439 (by omega)) F.m F.q F.c F.X w249014 hX
  have w336925 : w225675 F.w660904 ≤ E.Z ^ (2 * k + 22) := by
    have h := w206190 E (hO w670335 (by omega)) (ν := Fin F.M) F.m (fun _ => F.y) (fun _ => F.q₁) F.w220291
      (by simpa using w320062) (fun _ => w822780) w123109
    rw [show 2 * k + 21 + 1 = 2 * k + 22 by ring] at h
    exact h
  obtain ⟨hD, w910512⟩ := h5 E (hO w383179 (by omega)) F w320062
  have hV : ((E.Z ^ (k + 9))⁻¹) ^ 2 = (E.Z ^ (2 * k + 18))⁻¹ := by rw [inv_pow, ← pow_mul]; ring_nf
  have hZ2 : E.Z ^ 2 * (E.Z ^ (2 * k + 20))⁻¹ = (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [show E.Z ^ (2 * k + 20) = E.Z ^ (2 * k + 18) * E.Z ^ 2 by ring]; field_simp
  have w206824 : F.v990159 ^ 2 / F.M ≤ (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [div_eq_mul_inv, ← hZ2]
    exact mul_le_mul w929205 (inv_anti₀ (w806963 _) hM1) (inv_nonneg.2 w646646.le) (sq_nonneg _)
  have w205478 := w376869 E (hO w421463 (by omega)) F w320062
  have w906346 : w225675 F.w145145 ≤ 2 * (E.Z ^ (k + 9))⁻¹ := by
    refine w113671.w986281 (w603083 _) (mul_pos two_pos (w222497 _)).le ?_
    rw [mul_pow, hV]
    nlinarith [w222497 (2 * k + 18)]
  have w218191 : (E.A : ℝ) * w225675 F.w145145 ≤ E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    calc (E.A : ℝ) * w225675 F.w145145 ≤ (E.g.β * E.Z) * (2 * (E.Z ^ (k + 9))⁻¹) := by
          rw [hA]; exact mul_le_mul_of_nonneg_left w906346 (mul_pos hβ w253622).le
      _ = E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
          rw [show E.Z ^ (k + 9) = E.Z ^ k * E.Z ^ 8 * E.Z by ring]; field_simp <;> ring
  have w053404 : E.g.β * (E.Z ^ (k + 3))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹ := by
    rw [show E.Z ^ (k + 3) = E.Z ^ k * E.Z ^ 3 by ring, mul_inv]; ring
  have w416683 : E.g.β * (E.Z ^ (3 * k + 26))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ := by
    rw [show E.Z ^ (3 * k + 26) = E.Z ^ k * E.Z ^ (2 * k + 26) by ring, mul_inv]; ring
  rw [w416683] at hD
  have w260074 : dist F.w199037 (E.w306712 F.p) ≤
      E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ + E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    have h := dist_triangle F.w199037 F.x' (E.w306712 F.p)
    have h' := F.w536411
    linarith
  have w259127 : E.S.w907786 (E.w306712 F.p) = 0 := w414613 _
  have w310087 : E.S.w907786 F.x' = 0 := w414613 _
  have w681665 : E.S.w907786 (E.w306712 (E.ℛ.w293067 F.v116123 F.q F.X)) = 0 := w414613 _
  have w405240 : E.S.w907786 (E.S.v885041 (E.v911147 F.σ F.r F.X)) = 0 :=
    (E.S.v485645.w453492 (E.v911147 F.σ F.r F.X) (E.v911147 F.σ F.r F.X)).2.1
  have w167635 : dist (E.w306712 (E.ℛ.w293067 F.v116123 F.q F.X)) (E.S.v885041 (E.v911147 F.σ F.r F.X)) ≤
      (Real.sqrt E.N₁)⁻¹ * w225675 (E.v911147 F.σ F.r F.X) + E.g.β * (E.Z ^ (k + 3))⁻¹ :=
    h4 E (hO w905775 (by omega)) F.m F.r F.q F.σ F.X F.w562341 F.r_le F.w032480 F.m_le_n F.w208730 F.w364546 F.w871329
      F.w500236 F.w638398 F.adm F.side F.w213170 hX
  have ha := (le_abs_self _).trans (w113671.w200129 F.w362432 w405240 w681665)
  have w047994 : w225675 F.w362432 * dist (E.S.v885041 (E.v911147 F.σ F.r F.X)) (E.w306712 (E.ℛ.w293067 F.v116123 F.q F.X)) ≤
      w225675 F.w362432 * ((Real.sqrt E.N₁)⁻¹ * w225675 (E.v911147 F.σ F.r F.X) + E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) := by
    rw [← w053404, dist_comm]; exact mul_le_mul_of_nonneg_left w167635 (w603083 _)
  have w800715 : ∀ j, E.S.b F.w362432 (E.w306712 (E.ℛ.w293067 F.v116123 F.q F.X)) + (E.A : ℝ) * w225675 F.w660904 ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y (F.w890725 j) := fun j => h2 E (hO c2 (by omega)) F w320062 j
  haveI : Nonempty E.S.v485645.T.tow738040.X := ⟨E.S.v885041 0⟩
  have hw1 : ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ w646646.ne'
  have w513829 := v349236.w443555.w034315 E.S.v485645 F.Y Finset.univ
    (fun _ => ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹) F.w890725 (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) hw1
  have hb : E.S.b F.w362432 (E.w306712 (E.ℛ.w293067 F.v116123 F.q F.X)) + (E.A : ℝ) * w225675 F.w660904 ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y F.w199037 := by
    refine le_trans ?_ w513829
    calc _ = ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ *
          (E.S.b F.w362432 (E.w306712 (E.ℛ.w293067 F.v116123 F.q F.X)) + (E.A : ℝ) * w225675 F.w660904 ^ 2 -
            E.g.β * (E.Z ^ (k + 3))⁻¹) := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (w800715 j) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hc3 := (le_abs_self _).trans (F.w244117 w910512 w259127)
  have w780940 := (le_abs_self _).trans (w113671.w200129 F.w660904 w910512 w310087)
  have w337467 := h3 E (hO w915672 (by omega)) F w320062
  have w263374 := h1 E (hO c1 (by omega)) F w320062
  have w239012 : w225675 F.w362432 * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) ≤ E.Z * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_right w793224 (mul_nonneg he0 (w222497 3).le)
  have w260135 := mul_le_mul w793224 w260074 dist_nonneg w253622.le
  have w645496 := mul_le_mul w336925 hD dist_nonneg (w806963 _).le
  have n1 : E.Z * (E.Z ^ 3)⁻¹ = (E.Z ^ 2)⁻¹ := by field_simp <;> ring
  have w570428 : E.Z * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (w113671.v171493 w081952 (by omega : 3 ≤ 2 * k + 26)) w253622.le).trans n1.le
  have w074350 : E.Z * (E.Z ^ 8)⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (w113671.v171493 w081952 (by norm_num : 3 ≤ 8)) w253622.le).trans n1.le
  have w809400 : E.Z ^ (2 * k + 22) * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ := by
    rw [show E.Z ^ (2 * k + 26) = E.Z ^ (2 * k + 22) * E.Z ^ 4 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (w806963 _).ne', one_mul]
    exact w113671.v171493 w081952 (by norm_num)
  have w888237 : (E.Z ^ 3)⁻¹ ≤ (E.Z ^ 2)⁻¹ := w113671.v171493 w081952 (by norm_num)
  have w735523 : (E.Z ^ 2)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
  have w413276 := mul_le_mul_of_nonneg_left n1.le he0
  have w565278 := mul_le_mul_of_nonneg_left w570428 he0
  have w904834 := mul_le_mul_of_nonneg_left w074350 he0
  have w261417 := mul_le_mul_of_nonneg_left w809400 he0
  have w869872 := mul_le_mul_of_nonneg_left w888237 he0
  have w036596 := mul_le_mul_of_nonneg_left w735523 he0
  linarith [ha, hb, hc3, w780940, w337467, w263374, w047994, w260135, w645496, w239012, w413276, w565278, w904834, w261417, w869872, w036596, w053404]

end w920300.w541013

end
