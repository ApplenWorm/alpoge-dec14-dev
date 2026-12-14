import P.M59493
import P.M29287
import P.M20730

set_option autoImplicit false
noncomputable section
namespace w299695.P
open w810138 Matrix Complex
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
open v297605

theorem w171065 : w033933 := fun w664351 tm w410163 g M hM => by
  obtain ⟨Λ₁, Λ₂⟩ := w755921 hM
  have N := (w458534 g).2
  have w907948 : (((M / 2 : ℕ) : ℝ))⁻¹ ≤ (o153732 g : ℝ) ^ (-16 : ℤ) := by
    rw [_root_.zpow_neg, zpow_ofNat]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Λ₂)
  have w651582 : (o153732 g : ℝ) ^ (-16 : ℤ) ≤ 1 / 2 := (zpow_le_zpow_right₀ (by linarith) (show -16 ≤ -1 by norm_num)).trans (by
    rw [_root_.zpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith))
  have ke : ∀ (i i' : Option (Fin g)) j, (0 : ℝ) ≤ (w221971 i + w221971 i') j ∧ ((w221971 i + w221971 i') j : ℝ) ≤ 2 := fun i i' j => by
    have : ∀ i : Option (Fin g), 0 ≤ w221971 i j ∧ w221971 i j ≤ 1 := fun i => by
      cases i
      exacts [⟨le_rfl, zero_le_one⟩, by rw [w221971, Option.elim, Pi.single_apply]; split_ifs <;> omega]
    have a := this i
    have b := this i'
    rw [Pi.add_apply]
    exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩
  have ne : ∀ v ∈ w583508 g, ∀ i j c, w385834 M (w221971 i + w221971 j) c 1 v ≠ 0 := fun v w573381 i j c z => by
    have a := (w410163 g _ (fun l => (w221971 i + w221971 j) l - (c (.inr l) % 2 : ℕ) / M) (fun l => (c (.inl l) % 2 : ℕ) / M) [] Λ₁
      (fun l => by
        have : ((c (.inr l) % 2 : ℕ) : ℝ) / M ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (by
          have := (Nat.two_pow_pos _).trans_le Λ₁
          omega)) M.cast_nonneg
        have : 0 ≤ ((c (.inr l) % 2 : ℕ) : ℝ) / M := by positivity
        exact abs_le.2 ⟨by linarith [ke i j l], by linarith [ke i j l]⟩) (by simp) v w573381).2.1
    simp only [if_true, List.map_nil, List.prod_nil, one_div] at a
    rw [show w942729 _ _ _ (fun _ => 1) v = 0 from z, zero_div, zero_sub, norm_neg, norm_one] at a
    linarith
  obtain ⟨L, hL⟩ : ∃ L : (Fin g → ℤ) → w541248 g → ℂ, ∀ k v,
    ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2) = L k v := ⟨_, fun _ _ => rfl⟩
  have w763331 : ∀ k v, L k v ≠ 0 := fun k v => hL k v ▸ w994896.w714227 _
  have e : ∀ i i' (l : List (Fin g)), l.length ≤ 2 → w193074 (fun v => (o153732 g : ℝ) ^ (-16 : ℤ) * (l.map fun j =>
      (w580876 v j j ^ 2)⁻¹).prod) fun v => w385834 M (w221971 i + w221971 i') 0 (fun u => (l.map fun j => u j - (w221971 i + w221971 i') j).prod) v /
        L (w221971 i + w221971 i') v - if l = [] then 1 else 0 := fun i i' l hl => by
    have a := w410163 g _ (fun j => (w221971 i + w221971 i') j) 0 l Λ₁ (fun j => abs_le.2 ⟨by linarith [ke i i' j], by
      linarith [ke i i' j]⟩) hl
    generalize w221971 i + w221971 i' = k at a
    refine congr tm (mono tm a fun v _ => ?_) fun v _ => by simp [w385834, ← hL, Pi.zero_def]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right w907948 (List.prod_nonneg fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      positivity)
  have e₀ := fun i i' => ((tm g _ 0 _ 0).2.2.1 (e i i' [] (by simp))).2.2.2 fun _ _ => (mul_one _).trans_le w651582
  simp only [if_true, add_sub_cancel, List.map_nil, List.prod_nil, mul_one] at e₀
  have w734887 : ∀ i i', w193074 (fun _ => 4 * (o153732 g : ℝ) ^ (-16 : ℤ)) (w553964 M (w221971 i + w221971 i')) := fun i i' =>
    congr tm (mono tm (mul tm (e₀ i i').2 (const tm (2 * Real.pi * I)⁻¹)) fun v _ => by
      have : ‖(2 * Real.pi * I : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three])
      have := mul_le_of_le_one_right (show 0 ≤ (o153732 g : ℝ) ^ (-16 : ℤ) by positivity) this
      simp only [Pi.mul_apply, Pi.ofNat_apply]
      linarith) fun v _ => by rw [w553964, hL, div_eq_mul_inv (log _)]; rfl
  have z : w221971 (none : Option (Fin g)) = 0 := rfl
  have ψ : ∀ p, w193074 (fun _ => 16 * (o153732 g : ℝ) ^ (-16 : ℤ)) fun v : w541248 g => v034202 M v p := fun p =>
    congr tm (mono tm (add tm (add tm (add tm (w734887 (some p.1.1) (some p.1.2)) (v480196 (w734887 (some p.1.1) none)))
      (v480196 (w734887 (some p.1.2) none))) (w734887 none none)) fun _ _ => by linarith) fun v _ => by
        simp only [v034202, z, add_zero, sub_eq_add_neg]
  have Ψ : w892880 (-15) 0 0 fun v : w541248 g => sym (v034202 M v) := .v791119 tm (n := -16) N fun i j => by
    simp only [sym, of_apply, zpow_zero, mul_one]
    split_ifs <;> exact ψ _
  have ψ' : ∀ p, w193074 (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v : w541248 g => v034202 M v p := fun p => by
    simpa [sym, p.2, zpow_ofNat] using (Ψ.le tm : w892880 (-4) 0 0 _) p.1.1 p.1.2
  have D : w892880 (-15) 0 (-1) fun v : w541248 g => w469781 M v - 1 := .v791119 tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e (some i) none [j] (by simp)) (e₀ (some i) none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, zpow_zero, _root_.zpow_neg_one]
      linarith) fun v w573381 => by
      have a := (w560035 w664351 hM (w221971 (some i)) 0).sub' w664351 (w555021 w664351 w573381) (w057905 w664351 j) (w777558 w664351 (w221971 (some i) j))
      have b := (w560035 w664351 hM (w221971 (some i)) 0).w040872 (v := v) (w221971 (some i) j) fun _ => 1
      have n := ne v w573381 (some i) none 0
      have l := w763331 (w221971 (some i)) v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.one_def] at b n ⊢
      rw [a, b, if_neg (by simp), Matrix.sub_apply, show (1 : w300491 g) i j = w221971 (some i) j by
        simp [w221971, one_apply, Pi.single_apply, eq_comm], w469781, of_apply, Pi.one_def]
      field
  have m : w892880 (-15) (-1) (-1) (v817012 (g := g) M) := .v791119 tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e none none [i, j] (by simp)) (e₀ none none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, _root_.zpow_neg_one]
      linarith) fun v w573381 => by
      have l := w763331 0 v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.zero_apply, Int.cast_zero, sub_zero]
      rw [if_neg (by simp), v817012, of_apply, w744651, Pi.one_def]
      field
  obtain ⟨d, G⟩ := v208223 tm D (H := fun v => (2 * Real.pi * I : ℂ) • v817012 M v) (.v791119 tm (n := -15)
    (κ := 2 * ‖(2 * Real.pi * I : ℂ)‖) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_four]) fun i j =>
      mono tm (mul tm (const tm _) (m i j)) fun _ _ => (mul_assoc _ _ _).ge) Ψ
  simp only [add_sub_cancel] at d G
  refine ⟨ψ', fun i j => congr tm (G i j) fun v _ => by rw [w354531, show sym (v + _) = _ from w574846.map_add _ _]; rfl,
    fun v w573381 => ⟨ne v w573381, d v w573381, w537274 w573381 (d v w573381) ψ', fun p => ?_⟩⟩
  have x : ∀ i i', w385834 M (w221971 i + w221971 i') 0 1 v = ex (w553964 M (w221971 i + w221971 i') v) * L (w221971 i + w221971 i') v := fun i i' => by
    rw [w553964, hL, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (ne v w573381 _ _ _) (w763331 _ _)),
      div_mul_cancel₀ _ (w763331 _ _)]
  have x₁ := fun i => x i none
  have n := fun i => ne v w573381 i none 0
  simp only [z, add_zero] at x₁ n
  have s : ∀ i : Fin g, (fun j => (w221971 (some i) j : ℂ)) = Pi.single i 1 := fun i => funext fun j => by
    simp [w221971, Pi.single_apply]
  rw [eq_div_iff (mul_ne_zero (n _) (n _)), w744651, ← z, x, x₁, x₁, x₁]
  simp only [← hL, ← w994896.w958366, Pi.add_apply, Int.cast_add]
  rw [show (fun j => (w221971 (some p.1.1) j : ℂ) + w221971 (some p.1.2) j) = _ from congrArg₂ (· + ·) (s _) (s _), s, s, v034202,
    show v p = sym v p.1.1 p.1.2 by simp [sym, p.2]]
  refine congrArg _ ?_
  simp [z, mulVec_add, w625279 v p.1.1 p.1.2, ← Pi.zero_def]
  ring

end w299695.P
