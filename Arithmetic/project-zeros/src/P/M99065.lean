module

public import P.M42866
public import P.M73301
public import P.M17759
public import P.M25634
public import P.M81243
public import P.M28371
public import P.M42036
public import P.M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w958371.w392675 {E : w541013 L} (F : E.w958371) (u : ℝ≥0) : w354910 L := (1 - u) • F.y + u • F.s

namespace w386166

theorem w675895 {E : w541013 L} (F : E.w958371) (u : ℝ≥0) :
    F.w392675 u = E.w740982 fun τ j k => (1 - u) * (if k < w637528 F.τ F.i F.f τ j then 1 else 0) +
      u * (if k < F.w826070 τ j then 1 else 0) := by
  funext τ k μ
  simp only [w958371.w392675, w958371.y, w958371.w934726, w541013.v500975, w541013.w740982, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem w521375 {E : w541013 L} (F : E.w958371) {u : ℝ≥0} (hu : u ≤ 1) : w354910.w662836 E.g F.m (F.w392675 u) := by
  have hy : ∀ τ j, w637528 F.τ F.i F.f τ j ≤ F.m := fun τ j => by
    unfold w637528; split_ifs <;> [exact F.w079639.trans F.r_le; exact Nat.zero_le _]
  have hs : ∀ τ j, F.w826070 τ j ≤ F.m := fun τ j => by
    have h := F.w898228
    simp only [w958371.w826070, w637528, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.w079639.trans F.r_le
    · simpa using F.r_le
    · simp
  have hle : ∀ k a : ℕ, (if k < a then (1 : ℝ≥0) else 0) ≤ 1 := fun k a => by split_ifs <;> simp
  have hmono : ∀ k a : ℕ, (if k + 1 < a then (1 : ℝ≥0) else 0) ≤ if k < a then 1 else 0 := fun k a => by
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  rw [w675895]
  refine w777362.w528179.w958108 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · calc (1 - u) * (if k < w637528 F.τ F.i F.f τ j then 1 else 0) + u * (if k < F.w826070 τ j then 1 else 0)
        ≤ (1 - u) * 1 + u * 1 := add_le_add (mul_le_mul_of_nonneg_left (hle _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hle _ _) (by positivity))
      _ = 1 := by rw [mul_one, mul_one, tsub_add_cancel_of_le hu]
  · exact add_le_add (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity))
  · have h1 := hy τ j
    have h2 := hs τ j
    rw [if_neg (by omega), if_neg (by omega)]
    simp

theorem w090835 {E : w541013 L} (F : E.w958371) {u : ℝ≥0} (hu : u ≤ 1) :
    ∀ τ j μ, F.w392675 u τ j μ ≤ F.s τ j μ := by
  intro τ j μ
  have h := (w349815 F).1 τ j μ
  simp only [w958371.w392675, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (1 - u) * F.y τ j μ + u * F.s τ j μ ≤ (1 - u) * F.s τ j μ + u * F.s τ j μ := by gcongr
    _ = F.s τ j μ := by rw [← add_mul, tsub_add_cancel_of_le hu, one_mul]

variable {E : w541013 L} (F : E.w958371)

def w243174 (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => 0
  | some k => (1 - u) • E.ℛ.w293067 F.y F.q₁ (F.w220291 k)

def v576272 (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => u • E.ℛ.w293067 F.w456816 F.q F.X
  | some k => u • E.ℛ.w293067 F.s F.q₁ (F.w220291 k)

def w335936 (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => E.ℛ.w293067 (u • F.w456816) F.q F.X
  | some k => E.ℛ.w293067 (F.w392675 u) F.q₁ (F.w220291 k)

theorem v578396 {z t M e D₁ D₂ : ℝ} {κ k : ℕ} (hz : 100 ≤ z) (w846707 : 0 ≤ t) (ht : t ≤ z ^ κ) (w646646 : 0 ≤ M)
    (hM : M ≤ z ^ κ) (he0 : 0 ≤ e) (he : e ≤ (z ^ (3 * κ + 2 * k + 6))⁻¹) (w731726 : 0 ≤ D₁) (w027689 : 0 ≤ D₂)
    (h₁ : D₁ ^ 2 ≤ 4 * t * (z ^ (κ + 2 * k + 4))⁻¹) (h₂ : D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e)) :
    D₁ + (1 + t) * D₂ ≤ (z ^ k)⁻¹ := by
  have w333658 : 0 < z := by linarith
  simp only [← inv_pow] at h₁ he ⊢
  set y := z⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 w333658
  have hzy : z * y = 1 := mul_inv_cancel₀ w333658.ne'
  have hy1 : y ≤ 1 / 100 := by
    rw [hy, one_div]; exact inv_anti₀ (by norm_num) hz
  have w579332 : 1 ≤ z ^ κ := one_le_pow₀ (by linarith)
  have w722735 : t * y ^ κ ≤ 1 := by
    calc t * y ^ κ ≤ z ^ κ * y ^ κ := by gcongr
      _ = 1 := by rw [← mul_pow, hzy, one_pow]
  have w159705 : y ^ 4 ≤ 1 / 10 ^ 8 := by
    calc y ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
      _ = 1 / 10 ^ 8 := by norm_num
  have hyk : 0 ≤ (y ^ k) ^ 2 := sq_nonneg _
  have hB₁ : D₁ ≤ y ^ k / 2 := by
    have h : D₁ ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc D₁ ^ 2 ≤ 4 * t * y ^ (κ + 2 * k + 4) := h₁
        _ = 4 * (t * y ^ κ) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ ≤ 4 * 1 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ w731726 (by positivity)).1 h
  have hB₂ : (1 + t) * D₂ ≤ y ^ k / 2 := by
    have h1t : 1 + t ≤ 2 * z ^ κ := by linarith
    have hM1 : M + 1 ≤ 2 * z ^ κ := by linarith
    have h2' : D₂ ^ 2 ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) := by
      calc D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e) := h₂
        _ ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) :=
          mul_le_mul (by gcongr) (by linarith) (by linarith) (by positivity)
    have h : ((1 + t) * D₂) ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc ((1 + t) * D₂) ^ 2 = (1 + t) ^ 2 * D₂ ^ 2 := by ring
        _ ≤ (2 * z ^ κ) ^ 2 * (8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6))) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) h1t 2) h2' (sq_nonneg _) (by positivity)
        _ = 192 * (z * y) ^ (3 * κ + 2) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ = 192 * (y ^ k) ^ 2 * y ^ 4 := by rw [hzy, one_pow, mul_one]
        _ ≤ 192 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h
  linarith

end w386166

open w386166 in
theorem w635189 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ t : ℝ≥0, 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.v040221 F.w660904 ⊞₂ t • E.S.v040221 F.p)
          ((1 + t) • E.S.v040221 (E.ℛ.w293067 ((t / (1 + t)) • F.w456816) F.q F.X ⊞₂
            w381257 Finset.univ fun k => E.ℛ.w293067 (F.w392675 (t / (1 + t))) F.q₁ (F.w220291 k))) ≤ (E.Z ^ k)⁻¹ ∧
        w354910.w662836 E.g F.m (F.w392675 (t / (1 + t))) ∧ ∀ τ j μ, F.w392675 (t / (1 + t)) τ j μ ≤ F.s τ j μ := by
  intro κ k
  obtain ⟨c1, h1⟩ := w915326 hH κ (κ + 2 * k + 4)
  obtain ⟨c2, h2⟩ := w621177.w141112 (L := L)
  obtain ⟨w915672, h3⟩ := w200861.w837589.w880173 (L := L) (3 * κ + 2 * k + 6)
  obtain ⟨w905775, h4⟩ := w184827.w902757.w283708 (L := L)
  refine ⟨c1 + c2 + w915672 + w905775 + 1, fun E hE F hM t w038255 w400802 => ?_⟩
  have w400209 : E.v364617 c1 := hE.mono (by omega)
  have w238992 : E.v364617 c2 := hE.mono (by omega)
  have w303042 : E.v364617 w915672 := hE.mono (by omega)
  have w370334 : E.v364617 w905775 := hE.mono (by omega)
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hE.1
  have h1t : (1 + t) ≠ 0 := by positivity
  set u : ℝ≥0 := t / (1 + t) with w428303
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  have w905690 : (1 + t) * u = t := by rw [w428303]; field_simp
  have hs1 : (1 + t) * (1 - u) = 1 := by rw [mul_tsub, mul_one, w905690, add_tsub_cancel_right]
  refine ⟨?_, w521375 F hu1, w090835 F hu1⟩
  have w050328 : ∀ {a : w354910 L} {q : ℕ}, E.w323743 F.m a q → w733139 E.w E.sc E.w229224 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.w654594, E.w989337, h.2.2.2.1⟩
  have hy : E.w323743 F.m F.y F.q := F.w844991
  have w125360 : E.w323743 F.m F.w456816 F.q := F.w187452
  have hy₁ : E.w323743 F.m F.y F.q₁ := h2 E w238992 F.m 0 F.q F.q₁ F.y F.w844991 F.w521807 F.w722937
  have hs₁ : E.w323743 F.m F.s F.q₁ := h2 E w238992 F.m 0 F.q F.q₁ F.s F.w026731 F.w521807 F.w722937
  have w028570 : E.w323743 F.m (u • F.w456816) F.q := ⟨w125360.1, w125360.2.1, w125360.2.2.1, w122085 w125360.2.2.2.1 hu1, w125360.2.2.2.2⟩
  have huy : E.w323743 F.m ((1 - u) • F.y) F.q₁ :=
    ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, w122085 hy₁.2.2.2.1 tsub_le_self, hy₁.2.2.2.2⟩
  have hus : E.w323743 F.m (u • F.s) F.q₁ := ⟨hs₁.1, hs₁.2.1, hs₁.2.2.1, w122085 hs₁.2.2.2.1 hu1, hs₁.2.2.2.2⟩
  have w978027 : E.w323743 F.m (F.w392675 u) F.q₁ := ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, w521375 F hu1, hy₁.2.2.2.2⟩
  obtain ⟨hX, hXs, -, w911548⟩ := w180326 F
  obtain ⟨w123109, -⟩ := (w834876 (E := F.w220291)).1 hXs
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (3 * κ + 2 * k + 6))⁻¹ := h3 E w303042
  have hZ2 : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have w096747 : w521195 (0 : E.w.W.M.F) := fun p _ => by simp
  have w474630 : ∀ {x : E.w.W.M.F} {a : ℝ≥0}, a ≤ 1 → w225675 x ≤ E.Z ^ 2 → w225675 (a • x) ≤ E.Z ^ 2 := fun ha hx => by
    rw [w903466.w889675]
    exact le_trans (mul_le_of_le_one_left (w603083 _) (by exact_mod_cast ha)) hx
  have w629673 : ∀ i, w521195 (w243174 F u i) := by
    rintro (_ | j)
    · exact w096747
    · exact (E.ℛ.w252960 (F.w220291 j) (w050328 hy₁) hy₁.2.2.2.2 (w123109 j)).smul _
  have w311486 : ∀ i, w521195 (v576272 F u i) := by
    rintro (_ | j)
    · exact (E.ℛ.w252960 F.X (w050328 w125360) F.adm hX).smul _
    · exact (E.ℛ.w252960 (F.w220291 j) (w050328 hs₁) hs₁.2.2.2.2 (w123109 j)).smul _
  have w610499 : ∀ i, w521195 (w335936 F u i) := by
    rintro (_ | j)
    · exact E.ℛ.w252960 F.X (w050328 w028570) F.adm hX
    · exact E.ℛ.w252960 (F.w220291 j) (w050328 w978027) w978027.2.2.2.2 (w123109 j)
  have hfA : ∀ i, v050344 (F.w110366 i) (w243174 F u i) := by
    rintro (_ | j)
    · exact (w140289 _).1.zero
    · exact (w140289 _).1.smul _ _ (E.ℛ.fix (F.w220291 j) (w050328 hy₁) hy₁.2.2.2.2 (w123109 j))
  have hfB : ∀ i, v050344 (F.w110366 i) (v576272 F u i) := by
    rintro (_ | j)
    · exact (w140289 _).1.smul _ _ (E.ℛ.fix F.X (w050328 w125360) F.adm hX)
    · exact (w140289 _).1.smul _ _ (E.ℛ.fix (F.w220291 j) (w050328 hs₁) hs₁.2.2.2.2 (w123109 j))
  have hfC : ∀ i, v050344 (F.w110366 i) (w335936 F u i) := by
    rintro (_ | j)
    · exact E.ℛ.fix F.X (w050328 w028570) F.adm hX
    · exact E.ℛ.fix (F.w220291 j) (w050328 w978027) w978027.2.2.2.2 (w123109 j)
  have hnA : ∀ i, w225675 (w243174 F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · simpa [w243174] using hZ2
    · exact w474630 tsub_le_self (h4 E w370334 F.m F.q₁ F.y (F.w220291 j) hy₁ (w123109 j))
  have hnB : ∀ i, w225675 (v576272 F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact w474630 hu1 (h4 E w370334 F.m F.q F.w456816 F.X w125360 hX)
    · exact w474630 hu1 (h4 E w370334 F.m F.q₁ F.s (F.w220291 j) hs₁ (w123109 j))
  have w929843 : ∀ i, w225675 (w335936 F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact h4 E w370334 F.m F.q (u • F.w456816) F.X w028570 hX
    · exact h4 E w370334 F.m F.q₁ (F.w392675 u) (F.w220291 j) w978027 (w123109 j)
  have hd : ∀ i, dist (w243174 F u i ⊞₂ v576272 F u i) (w335936 F u i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := by
    rintro (_ | j)
    · have d := w920300.v476373.v638665 E.ℛ hu1 hc1 (w050328 w125360) (w050328 w028570) F.adm hX
      have he0 := le_trans dist_nonneg d
      simp only [w243174, v576272, w335936, w903466.w305512]
      rw [dist_comm]
      linarith
    · have d1 := w920300.v476373.v638665 E.ℛ tsub_le_self hc1 (w050328 hy₁) (w050328 huy) hy₁.2.2.2.2 (w123109 j)
      have d2 := w920300.v476373.v638665 E.ℛ hu1 hc1 (w050328 hs₁) (w050328 hus) hs₁.2.2.2.2 (w123109 j)
      have d3 : dist (E.ℛ.w293067 (F.w392675 u) F.q₁ (F.w220291 j)) (E.ℛ.w293067 ((1 - u) • F.y) F.q₁ (F.w220291 j) ⊞₂
          E.ℛ.w293067 (u • F.s) F.q₁ (F.w220291 j)) ≤ E.sc.e * E.sc.T ^ 2 :=
        w920300.v476373.w830214 E.ℛ hc1 (w050328 huy) (w050328 hus) (w050328 w978027) hy₁.2.2.2.2 (w123109 j)
      have w485701 := w903466.w933315 ((1 - u) • E.ℛ.w293067 F.y F.q₁ (F.w220291 j)) (u • E.ℛ.w293067 F.s F.q₁ (F.w220291 j))
        (E.ℛ.w293067 ((1 - u) • F.y) F.q₁ (F.w220291 j)) (E.ℛ.w293067 (u • F.s) F.q₁ (F.w220291 j))
      have w531433 := dist_triangle ((1 - u) • E.ℛ.w293067 F.y F.q₁ (F.w220291 j) ⊞₂ u • E.ℛ.w293067 F.s F.q₁ (F.w220291 j))
        (E.ℛ.w293067 ((1 - u) • F.y) F.q₁ (F.w220291 j) ⊞₂ E.ℛ.w293067 (u • F.s) F.q₁ (F.w220291 j)) (E.ℛ.w293067 (F.w392675 u) F.q₁ (F.w220291 j))
      rw [dist_comm] at d1 d2 d3
      simp only [w243174, v576272, w335936]
      linarith
  have hN := w023890.w554884 E.w F.w110366 w911548 (w243174 F u) (v576272 F u) (w335936 F u) (E.Z ^ 2)
    (3 * (E.sc.e * E.sc.T ^ 2)) w629673 w311486 w610499 hfA hfB hfC hnA hnB w929843 hd
  set w654877 := E.ℛ.w293067 (u • F.w456816) F.q F.X ⊞₂ w381257 Finset.univ fun k => E.ℛ.w293067 (F.w392675 u) F.q₁ (F.w220291 k) with w448513
  have hA : w381257 Finset.univ (w243174 F u) = (1 - u) • F.w660904 := by
    rw [w920300.v476373.w352778 w911548 _ w629673 hfA]
    simp only [w243174, w903466.w305512, w958371.w660904, w080701.w024786]
  have hB : w381257 Finset.univ (v576272 F u) = u • F.p := by
    rw [w920300.v476373.w352778 w911548 _ w311486 hfB]
    simp only [v576272, w958371.p, w080701.w024786, w903466.w658576]
  have hC : w381257 Finset.univ (w335936 F u) = w654877 := by
    rw [w920300.v476373.w352778 w911548 _ w610499 hfC]
    simp only [w335936, w448513]
  rw [hA, hB, hC, Fintype.card_option, Fintype.card_fin] at hN
  push_cast at hN
  have w269974 : (1 + t) • ((1 - u) • F.w660904 ⊞₂ u • F.p) = F.w660904 ⊞₂ t • F.p := by
    rw [w903466.w658576, smul_smul, smul_smul, hs1, w905690, one_smul]
  have w114966 : dist (E.S.v040221 (F.w660904 ⊞₂ t • F.p)) ((1 + t) • E.S.v040221 w654877) ≤
      ((1 + t : ℝ≥0) : ℝ) * dist ((1 - u) • F.w660904 ⊞₂ u • F.p) w654877 := by
    rw [← w379801.w704844.w048352, ← w269974, ← w903466.v039638]
    exact w379801.w704844.w167573 E.S _ _
  push_cast at w114966
  have hR := w379801.w704844.w224839 E.S F.w660904 (t • F.p)
  rw [w379801.w704844.w048352, w903466.w659468, w903466.w659468, dist_comm] at hR
  obtain ⟨w328306, w995658⟩ := h1 E w400209 F hM
  have w328243 : w530770 (E.S.v040221 F.w660904) (E.S.v040221 F.p) - w530770 F.w660904 F.p ≤ 2 * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    rw [w903466.w044525 (E.S.v040221 F.w660904), w903466.w044525 F.w660904]
    linarith
  have w846707 : (0 : ℝ) ≤ t := t.2
  have hD1 : dist (E.S.v040221 F.w660904 ⊞₂ t • E.S.v040221 F.p) (E.S.v040221 (F.w660904 ⊞₂ t • F.p)) ^ 2 ≤
      4 * t * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_left w328243 w846707]
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 :=
    le_trans dist_nonneg (w920300.v476373.v638665 E.ℛ hu1 hc1 (w050328 w125360) (w050328 w028570) F.adm hX)
  have hfin := v578396 E.w472339 w846707 w400802 (Nat.cast_nonneg F.M) hM he0 w251178 dist_nonneg dist_nonneg hD1 hN
  linarith [dist_triangle (E.S.v040221 F.w660904 ⊞₂ t • E.S.v040221 F.p) (E.S.v040221 (F.w660904 ⊞₂ t • F.p)) ((1 + t) • E.S.v040221 w654877)]

end w920300.w541013

end
