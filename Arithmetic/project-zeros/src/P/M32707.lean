module
public import P.M64867

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w122954
variable {K : Type} [Field K] {M : w322504.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem w866856 {𝔟 w359321 : w657597 M} (h : 𝔟 ≤ w359321) (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M) :
    𝔟.w467236 g c ≤ w359321.w467236 g c := by
  unfold w657597.w467236 w657597.v382616
  exact iSup_mono fun j => inf_le_inf_right _ <| sup_le_sup_right
    (v747052.Sub.v146988 _ (inf_le_inf_right _ (w657597.w724590 h g _))) _

private theorem w120069 {n : ℕ} (A : Fin n → M.Sub Unit) (j : Fin n) :
    (w264436 A).map (v724479 K n j) = A j := by
  refine le_antisymm (w876561 fun w hw => ?_) (w876561 fun w hw => ?_)
  · obtain ⟨x, hx, rfl⟩ := w677084.1 hw
    rw [w121207]; exact (w380618 A x).1 hx j
  · refine w677084.2
      ⟨Pi.single j w, (w380618 A _).2 fun i => ?_, by rw [w121207, Pi.single_eq_same]⟩
    rcases eq_or_ne i j with rfl | hi
    · rw [Pi.single_eq_same]; exact hw
    · rw [Pi.single_eq_of_ne hi]; exact (A i).1.zero_mem

theorem w450087 (hg : g.det ≠ 0) (c : v174840 M) (S : M.Sub Unit) : (w657597.const S).w467236 g c =
    c.w888118 Unit S := by
  set f : ℤ → M.Sub Unit := fun m => ((S ⊓ v512875 c.z m) ⊔ v512875 c.z (m + 1)) ⊓ v512875 c.z' (-m) with hf
  have hcell (j : Fin (2 * c.R + 1)) : (w657597.const S).v382616 g c.z c.R j ⊓ v512875 c.z' (-(c.R - j)) =
      f (c.R - j) := by
    unfold w657597.v382616
    rw [w657597.w494597 S hg, w139815, w120069]
    simp [hf, v512875]
  rw [w307210, w618373, iSup_congr hcell]
  refine le_antisymm (iSup_le fun j => le_iSup f _) (iSup_le fun m => ?_)
  by_cases hm : -(c.R : ℤ) ≤ m ∧ m ≤ c.R
  · refine le_iSup_of_le ⟨(c.R - m).toNat, by omega⟩ (le_of_eq (congrArg f ?_))
    simp; omega
  · rcases not_and_or.1 hm with hm | hm
    · simp only [hf]; rw [w876114 c.w318804 (by omega)]; simp
    · simp only [hf]; rw [w876114 c.int (by omega), w876114 c.int (by omega)]; simp

section Cells
variable {c c' : v174840 M} {m : ℤ} (hz : c'.z = c.z.v933416 m) (hz' : c'.z' = c.z'.v933416 (-m))
include hz hz'

omit hz' in
private theorem w665388 (k : ℤ) : v512875 c'.z k = v512875 c.z (k - m) := by
  simp only [v512875, hz, w560912.w328518, Int.cast_sub]

omit hz in
private theorem w353272 (k : ℤ) : v512875 c'.z' k = v512875 c.z' (k + m) := by
  simp only [v512875, hz', w560912.w328518, Int.cast_add, sub_neg_eq_add]

omit hz hz' in
private theorem w672595 {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ}
    (h : ∀ i : ℕ, s (N - i) = s' (N' - i)) :
    w247121 s n N = w247121 s' n N' := by
  unfold w247121; congr 1; funext i; exact h i

theorem w160183 (hg : g.det ≠ 0) (𝔟 : w657597 M) : v288850 𝔟 g c' = v288850 𝔟 g c := by
  have key (n : ℕ) (N : ℤ) (h₀ : (c'.R : ℤ) ≤ N) (h₁ : N + c'.R < n) (h₂ : (c.R : ℤ) ≤ N - m)
      (h₃ : N - m + c.R < n) : v288850 𝔟 g c' = v288850 𝔟 g c := by
    rw [← w584128 𝔟 hg h₀ h₁, ← w584128 𝔟 hg h₂ h₃]
    have e (k : ℤ) : w247121 (v512875 c'.z) n k = w247121 (v512875 c.z) n (k - m) :=
      w672595 fun i => by rw [w665388 hz]; congr 1; ring
    have e₃ : v930599 c' n N = v930599 c n (N - m) :=
      w672595 fun i => by simp only [w665388 hz, w353272 hz']; ring_nf
    unfold lead v762676; rw [e, e, e₃, add_sub_right_comm]
  exact key (2 * (c'.R + c.R + m.natAbs) + 1) (c'.R + c.R + m.natAbs)
      (by omega) (by omega) (by omega) (by omega)

theorem w512341 (S : M.Sub Unit) : (swap c').w888118 Unit S = (swap c).w888118 Unit S := by
  rw [w618373, w618373]
  refine ((Equiv.addRight m).iSup_congr fun k => ?_)
  simp only [swap, Equiv.coe_addRight, w665388 hz, w353272 hz']
  ring_nf

theorem w832619 (hg : g.det ≠ 0) (𝔟 : w657597 M) : 𝔟.w467236 g c' = 𝔟.w467236 g c := by
  rw [w069220, w069220, w160183 hz hz' hg, w512341 hz hz']
end Cells

theorem w727116 (hg : g.det ≠ 0) (𝔟 : w657597 M) {c c' : v174840 M} (hz : c'.z = c.z)
    (hz' : c'.z' = c.z') :
    𝔟.w467236 g c' = 𝔟.w467236 g c :=
  w832619 (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem w829192 (hg : g.det ≠ 0) (𝔟 : w657597 M) {c : v174840 M} (hz : c.z = 0) : 𝔟.w467236 g c =
    𝔟.v892529 (w110438 g) := by
  obtain ⟨c₀, h₁, h₂, h₃⟩ : ∃ c₀ : v174840 M, c₀.z = c.z ∧ c₀.z' = c.z' ∧ c₀.R = 0 :=
    ⟨⟨c.z, c.z', 0, c.w224517, by rw [hz]; exact w327685.v665726⟩, rfl, rfl, rfl⟩
  rw [w727116 hg 𝔟 (c := c₀) (c' := c) h₁.symm h₂.symm]
  obtain ⟨z, z', R, w339905, hi⟩ := c₀
  have hi' := v174840.w318804 ⟨z, z', R, w339905, hi⟩
  simp only at h₃ hi'; subst h₃
  have t₀' : z'.step 0 = ⊤ := by simpa using hi'.2.1
  have e₀ := w121207 (M := M) (0 : Fin 1)
  simp only [Fin.val_zero] at e₀
  have hcell : 𝔟.v382616 g z 0 0 = 𝔟.v892529 (w110438 g) := by
    rw [← w657597.w199389 𝔟 hg]
    refine le_antisymm (w876561 fun w hw => ?_) (w876561 fun w hw => ?_)
    · obtain ⟨x, hx, -, hw⟩ := (w549712 (j := ⟨0, by omega⟩)).1 hw
      rw [w876114 hi (by simp), w680132, sub_eq_zero] at hw
      exact w677084.2 ⟨x, hx, by rw [e₀]; exact hw.symm⟩
    · obtain ⟨x, hx, rfl⟩ := w677084.1 hw
      refine (w549712 (j := ⟨0, by omega⟩)).2 ⟨x, hx, fun i => ?_, ?_⟩
      · rw [w129404 hi (by simp)]; exact w425913 _
      · rw [w876114 hi (by simp), w680132, e₀]; exact sub_self _
  unfold w657597.w467236; dsimp only
  refine le_antisymm (iSup_le fun ⟨j, hj⟩ => ?_) (le_iSup_of_le ⟨0, by omega⟩ ?_)
  · obtain rfl : j = 0 := by omega
    simp [t₀', hcell]
  · simp [t₀', hcell]

section w971137
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem w444785 (h : ∀ k < i, y k ∈ U) : v089970 M.W T y i - T i i • y i ∈ U := by
  rw [w830422, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hk | hk
  · exact U.smul_mem _ (h k hk)
  · rw [hT i k hk, zero_smul]; exact U.zero_mem

private theorem w708199 (h : ∀ k ≤ i, y k ∈ U) : v089970 M.W T y i ∈ U := by
  simpa using U.add_mem (w444785 hT fun k hk => h k hk.le) (U.smul_mem (T i i) (h i le_rfl))
end w971137

private theorem w513333 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    w741098 τ e i k = if (k : ℕ) ≤
        i then τ 0 0 ^ (k : ℕ) * (w881701 τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  have hl : w881701 τ 0 = C (τ 0 0) * X := by simp [w881701, h]
  simp only [w741098, hl, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem w504714 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0)
    (hg : g.det ≠ 0)
    (𝔟 : w657597 M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.v382616 (τ * g) z R j ≤ 𝔟.v382616 g z R j :=
        by
  have w980622 : (τ * g).det ≠ 0 := by simp [hτ, hg]
  simp [Matrix.det_fin_two, h] at hτ
  conv_lhs => unfold w657597.v382616
  refine sup_le ?_ le_sup_right
  have hmono := w657597.w668166 𝔟 w980622 (2 * R + 1)
  rw [w657597.w324956, inf_comm, w694147.w140345 hmono.directed_le, w322504.v818941]
  refine iSup_le fun e => (v747052.Sub.v146988 _
      (inf_le_inf_left _ (hmono (Nat.le_add_right e (2 * R + 1))))).trans ?_
  have hE : 2 * R + 1 ≤ e + (2 * R + 1) := Nat.le_add_left _ _
  refine w876561 fun w hw => ?_
  obtain ⟨x, ⟨hxD, a, ha, rfl⟩, rfl⟩ := w677084.1 hw
  set T := w741098 τ (e + (2 * R + 1)) with w921673
  replace ha : v089970 M.W (w741098 g _) (v089970 M.W T a) ∈ (𝔟.b _).1 := by rwa [w240270, ← w582074]
  have hT : ∀ i k, i < k → T i k = 0 :=
      fun i k hik => by simp [w921673, w513333 h, not_le.2 hik]
  set J : Fin (e + (2 * R + 1)) := Fin.castLE hE j
  set c := T J J with w215133
  have hc : c ≠ 0 := by
    simp [w215133, w921673, w513333 h, coeff_zero_eq_eval_zero, w881701, hτ]
  have hx : ∀ i : Fin (2 * R + 1), v089970 M.W (trunc K _ _) a i = a (Fin.castLE hE i) :=
      fun i => by rw [w581434 hE]
  have w648890 : ∀ i :
      Fin (2 * R + 1), a (Fin.castLE hE i) ∈ (z.step (R - i + if (i : ℕ) < j then 1 else 0)).v602622 :=
    fun i => by rw [← hx]; exact (w380618 _ _).1 hxD i
  have w499190 : ∀ k i : ℕ, k ≤ i → (R - i + if i < (j : ℕ) then 1 else 0 : ℝ) ≤ R - k + if k <
      (j : ℕ) then 1 else 0 := by
    intro k i hki; have : (k : ℝ) ≤ i := Nat.cast_le.2 hki
    split_ifs <;> linarith
  have hA : ∀ i : Fin (2 * R + 1), v089970 M.W (trunc K _ _) (v089970 M.W T a) i ∈
      (z.step (R - i + if (i : ℕ) < j then 1 else 0)).v602622 := fun i => by
    rw [w581434 hE]; beta_reduce
    refine w708199 hT fun k hk => ?_
    exact w319274 (z.anti (w499190 k i hk)) (w648890 ⟨k, lt_of_le_of_lt hk i.2⟩)
  have hB : v089970 M.W T a J - c • a J ∈ (z.step (R - j + 1)).v602622 := by
    refine w444785 hT fun k hk => ?_
    have hk' : (k : ℕ) < j := hk
    have := w648890 ⟨k, by have := j.2; omega⟩
    simp only [hk', ↓reduceIte] at this
    exact w319274 (z.anti (by have : (k : ℝ) < j := Nat.cast_lt.2 hk'; linarith)) this
  have hy : v089970 M.W (trunc K _ _) (v089970 M.W T a) ∈ (𝔟.w324956 g (2 * R + 1)).1 := by
    rw [w657597.w324956]
    exact v747052.Sub.v186788.1 (le_iSup (fun e' => ((𝔟.b e').v663963 (w741098 g e')).map (trunc K _ e'))
      (e + (2 * R + 1))) (v747052.Sub.v501117.2 ⟨_, v747052.Sub.v205885.2 ha, rfl⟩)
  unfold w657597.v382616
  rw [w121207, hx]
  refine w688056.2 ⟨v089970 M.W (v724479 K _ j) (c⁻¹ • v089970 M.W (trunc K _ _) (v089970 M.W T a)) (),
    w677084.2 ⟨_,
        ⟨Submodule.smul_mem _ _ hy, (w380618 _ _).2 fun i => Submodule.smul_mem _ c⁻¹ (hA i)⟩,
            rfl⟩, ?_⟩
  rw [w121207, Pi.smul_apply, w581434 hE]
  convert Submodule.smul_mem _ (-c⁻¹) hB using 1
  simp [smul_sub, smul_smul, hc]
  abel

theorem w406379 (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : w657597 M) (c : v174840 M) : 𝔟.w467236 g' c = 𝔟.w467236 g c := by
  have w881442 {u v : Matrix (Fin 2) (Fin 2) K} {b : K} (hu : u.det ≠ 0) (w573381 : v.det ≠ 0)
      (hvu : v 0 = b • u 0)
      (j : Fin (2 * c.R + 1)) : 𝔟.v382616 v c.z c.R j ≤ 𝔟.v382616 u c.z c.R j := by
    have hu' := hu.isUnit
    have e : v * u⁻¹ * u = v := Matrix.nonsing_inv_mul_cancel_right _ _ hu'
    have w254759 : (v * u⁻¹) 0 1 = 0 := by
      have w961853 : ∀ k, v 0 k = b * u 0 k := fun k => by rw [hvu]; rfl
      rw [Matrix.mul_apply]
      simp_rw [w961853, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu']
      simp
    have w557112 : (v * u⁻¹).det ≠ 0 := left_ne_zero_of_mul (b := u.det) (by rwa [← Matrix.det_mul, e])
    simpa [e] using w504714 w254759 w557112 hu 𝔟 c.z j
  have ha : a ≠ 0 := by
    rintro rfl; apply hg'
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1]
  have h' : g 0 = a⁻¹ • g' 0 := by simp [h, smul_smul, ha]
  unfold w657597.w467236
  exact iSup_congr fun j => congrArg (· ⊓ _) (le_antisymm (w881442 hg hg' h j) (w881442 hg' hg h' j))

end w904492.w122954
end w357961
