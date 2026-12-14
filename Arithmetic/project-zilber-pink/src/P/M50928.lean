import P.M31251
import P.M64289

set_option autoImplicit false
noncomputable section
namespace w175273.v074069
open Matrix Complex w581521
open w810138 (v460876 w300491 w467740 v886128 w805591 w073643 w238469 v089970 den)
open w228282 (w982834 w833695 v918804 low v602622 v394629 w008834)
open w228282.v542856
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w810138.w529675 g M))}

theorem w346925 (H : v405338) {γ : w467740 (g + r)} (a : w228282.w419489 γ) {T : w300491 (g + r)} (t : T ∈ w982834 g r) :
    v385319 T = ‖(den γ.1 T).det‖ ^ 2 * v385319 (v089970 γ.1 T) := by
  refine w537878 t.1 (H.w688049 a t).1 (by ext; simp) ?_ (fun j => funext fun k => ?_) (w603337 (H.w783438 a t))
  · have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
    rw [map_mul, map_mul] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_J] at this
    exact this
  · have := congrArg (Int.cast : ℤ → ℂ) (congrFun (a j) k)
    simpa [low, Pi.single_apply, apply_ite (Int.cast : ℤ → ℂ)] using this
theorem w385641 (H : v405338) (G : w228282.w767388 g M c 𝒯) {f : w300491 (g + r) → ℂ} {m : w228282.w599178 r ℚ} {e : ℕ} {K : ℝ} (K0 : 0 ≤ K)
    (h : ∀ T ∈ w982834 g r, ‖f T‖ ^ 2 * v385319 T ^ e ≤ K * ‖w532367 m (w833695 T)‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ w982834 g r, ‖f T‖ ≤ C * ‖w810138.w814753 M (v918804 T)‖ ^ (2 * e) * ‖w532367 m (w833695 T)‖ := by
  have c0 := G.red.1
  refine w854743 H G (C := √(K / ((c ^ 2) ^ g) ^ e)) (Real.sqrt_nonneg _) fun γ a T t => ?_
  have x := h _ (H.w688049 a t.1)
  rw [w040937, H.w490438 a t.1, ← w040937] at x
  have y : ((c ^ 2) ^ g) ^ e ≤ v385319 T ^ e := pow_le_pow_left₀ (by positivity) (w462018 c0 t.2.1) e
  rw [w346925 H a t.1, mul_pow, ← pow_mul ‖_‖] at y
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖f (v089970 γ.1 T)‖ ^ 2 * (‖(den γ.1 T).det‖ ^ (2 * e) * v385319 (v089970 γ.1 T) ^ e) := mul_le_mul_of_nonneg_left y (by positivity)
    _ = ‖(den γ.1 T).det‖ ^ (2 * e) * (‖f (v089970 γ.1 T)‖ ^ 2 * v385319 (v089970 γ.1 T) ^ e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left x (by positivity)

theorem v452230 (H : v405338) (w743280 : w008834) (st : w810138.w468293) (w747348 : w228282.w971503) (hb : w228282.w701186) (w959335 : w228282.w588623) (w910061 : w748115) (tr : w924645) (fr : w846000) : v739701 := by
  rintro n g r 𝔲 D ρ T₀ μ₀ P h₀ M c 𝒯 Γ G im F ⟨k, s, f, hf, hF⟩
  have w841755 := hb g r M c 𝒯 G
  obtain ⟨-, B, t, w187344, -, hB⟩ := fr n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨t1, t2, -⟩ := tr n g r 𝔲 D ρ T₀ μ₀ P h₀
  have law : ∀ T μ p (a : w427199 n ℂ) T', w588642 ρ T μ → w691908 ρ ℂ p a → w588642 ρ T' (a *ᵥ μ) → ∃ (d : w300491 (g + r)) (z : ℂ),
      p * w073643 T = w073643 T' * d ∧ (d = 1 → z = 1) ∧ z ^ 2 = d.det ^ (2 * (g + r + 1)) ∧
        ∀ χ ∈ s, f χ (aᵀ * Matrix.of (B T')) = z ^ k * f χ (B T) := fun T μ p a T' h A h' => by
    obtain ⟨d, y, d1, d2, d3, w485701, w531433⟩ := (hB T μ h).2.2 p a T' A h'
    have w253539 : y.det ≠ 0 := fun o => pow_ne_zero _ d2 (by rw [← w485701, o, zero_pow two_ne_zero])
    refine ⟨d, y.det, d1, fun o => by rw [d3 o, det_one], w485701, fun χ m => ?_⟩
    have := (hf χ m).1.wt μ _ (hB T μ h).1 y⁻¹ (by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero w253539)
    rw [← w531433, mul_nonsing_inv_cancel_right _ _ (Ne.isUnit w253539), det_nonsing_inv, Ring.inverse_eq_inv'] at this
    rw [← this, mul_left_comm, ← mul_pow, mul_inv_cancel₀ w253539, one_pow, mul_one]
  have w788783 : ∀ χ ∈ s, ∃ m, w371044 M (2 * ((g + r + 1) * k)) m fun T => f χ (B T) := fun χ x => by
    obtain ⟨m, e⟩ := P.v498322 w910061 H.m1 χ
    have w899098 : ∀ T ∈ w982834 g r, ∀ S : w300491 r, S.IsSymm → f χ (B (T + v394629 g S)) = w532367 m S * f χ (B T) := fun T u S y => by
      obtain ⟨μ, h⟩ := P.w922289 w743280 u
      obtain ⟨v, v2, q⟩ := P.w100606 w910061 y
      obtain ⟨A, w⟩ := P.w255345 w910061 H.m1 H.w894543 H.w258653 y q
      obtain ⟨d, z, d1, d2, -, d3⟩ := law T μ _ _ _ h A (w T μ h)
      have := ((hf χ x).1.index v v2 _ _ (hB _ _ (w T μ h)).1).symm.trans (d3 χ x)
      rw [d2 (by rw [w975763 d1, w727084, ← fromBlocks_one, fromBlocks_add]; simp), one_pow, one_mul] at this
      rw [← this, ← mul_assoc, w532367, e S v y q, one_mul]
    obtain ⟨C, hC⟩ := (hf χ x).1.bdd μ₀ _ (hB _ _ h₀).1
    have q0 : 0 ≤ v385319 T₀ := h₀.1.2.2.det_pos.le
    refine ⟨m, (hf χ x).1.holo.differentiableOn.comp w187344.differentiableOn fun T u => (P.w922289 w743280 u).imp fun μ h => (hB _ μ h).1,
      w899098, w385641 H G (K := C ^ 2 * v385319 T₀ ^ ((g + r + 1) * k) * ‖w532367 m (-w833695 T₀)‖ ^ 2) (by positivity) fun T u => ?_⟩
    have y : (w833695 T₀ - w833695 T).IsSymm := ((H.w894543 g r).1 _ h₀.1).2.1.sub ((H.w894543 g r).1 _ u).2.1
    obtain ⟨u1, w780697, w991243, -⟩ := H.w255345 u y
    obtain ⟨μ, h⟩ := P.w922289 w743280 u1
    obtain ⟨p, a, A, w⟩ := t2 _ μ h (by rw [w991243, add_sub_cancel])
    have A' := A.map ofRealHom
    obtain ⟨d, z, d1, -, d2, d3⟩ := law _ μ _ _ T₀ h A' (w.symm ▸ h₀)
    have w087246 := w537878 u1.1 h₀.1.1 (by ext; simp) (SymplecticGroup.mem_iff'.1 A'.1) A'.2.1 d1
    rw [v385319, w780697, ← v385319] at w087246
    have b := pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (d3 χ x)).symm.trans_le (hC a (t1 p a A))) 2
    have i : f χ (B T) = w532367 m (-w833695 T₀) * w532367 m (w833695 T) * f χ (B (T + v394629 g (w833695 T₀ - w833695 T))) := by
      rw [w899098 T u _ y, ← mul_assoc, ← w366231, ← w366231, show -w833695 T₀ + w833695 T + (w833695 T₀ - w833695 T) = 0 by abel, w940852, one_mul]
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm k, pow_mul, ← norm_pow, d2, norm_pow, ← pow_mul, mul_assoc 2] at b
    rw [i, w087246, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, ← pow_mul ‖d.det‖]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right b (show 0 ≤ v385319 T₀ ^ ((g + r + 1) * k) * ‖w532367 m (-w833695 T₀)‖ ^ 2 *
      ‖w532367 m (w833695 T)‖ ^ 2 by positivity)).trans_eq ?_) <;> ring
  obtain ⟨e, e0, w574703⟩ := wt H st G.w441847 (θ := w228282.co (g := g) (r := r) M) fun T u x => w521492 w747348 u x
  have w := w508862 w520105 (d := 0) (Submodule.sum_mem (w930344 g M _ Set.univ) fun χ x =>
    (w788783 χ x).elim fun m h => h.v460018 trivial) (2 * e)
  have := w857241 w747348 w959335 G w841755 w fun T u T' u' z hz => by
    obtain ⟨δ, x, rfl⟩ := w841755.sep T u T' u' ⟨z, fun o => ((w841755.off T' u').2 none).elim fun c q => q (by simp [hz, o]), hz⟩
    obtain ⟨a, b⟩ := (w841755.mem δ).1 x
    obtain ⟨γ, m, A⟩ := im.2 δ x
    obtain ⟨μ, h⟩ := P.w922289 w743280 u
    obtain ⟨A', h'⟩ := h.v089970 H.w079641 H.w258653 A
    obtain ⟨d, y, d1, -, d2, d3⟩ := law T μ _ _ _ h A' h'
    obtain rfl : d = den δ.1 T := w975763 d1
    simp only [Pi.pow_apply, Finset.sum_apply]
    rw [Finset.sum_congr rfl fun χ q => ((hf χ q).1.inv γ m _ _ (hB _ _ h').1).symm.trans (d3 χ q), ← Finset.mul_sum, mul_pow,
      pow_mul z, w574703 δ a b T u z hz, ← pow_mul y, show k * (2 * e) = 2 * (k * e) by ring, pow_mul y, d2, ← pow_mul, ← pow_mul]
    congr 2; ring
  refine (congrArg (w228282.v556251 _ _) (Set.ext fun T => ?_)).mpr this
  simp only [Set.mem_setOf_eq, Pi.pow_apply, Finset.sum_apply, pow_eq_zero_iff (mul_ne_zero two_ne_zero e0.ne')]
  exact ⟨fun ⟨μ, h, z⟩ => ⟨h.1, (hF μ _ (hB T μ h).1).1 z⟩, fun ⟨u, z⟩ =>
    (P.w922289 w743280 u).imp fun μ h => ⟨h, (hF μ _ (hB T μ h).1).2 z⟩⟩

end w175273.v074069
