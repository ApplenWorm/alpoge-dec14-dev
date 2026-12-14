import Mathlib
import P.M41451

set_option autoImplicit false

namespace w228282.w205866

variable {κ : Type}

private theorem w216329 (x : κ → ℂ) : w810138.w478944 x x := ⟨1, one_ne_zero, (one_smul ℂ x).symm⟩

private theorem w865250 {a b y z : κ → ℂ} (hy : w810138.w478944 a y) (hz : w810138.w478944 b z)
    (hyz : w810138.w478944 y z) : w810138.w478944 a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  refine ⟨t⁻¹ * u * s, by simp [hs, ht, hu], funext fun c => ?_⟩
  have hc := congrFun h c
  simp only [Pi.smul_apply, smul_eq_mul] at hc ⊢
  calc b c = t⁻¹ * (t * b c) := by field_simp
    _ = t⁻¹ * u * s * a c := by rw [hc]; ring

private theorem w680718 {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : w810138.F.w047238 E d x)
    (hp : w810138.w478944 x y) : w810138.F.w047238 E d y := by
  obtain ⟨L, hL, hr, hx⟩ := h
  obtain ⟨s, hs, rfl⟩ := hp
  refine ⟨L, hL, hr, fun c₀ c => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hs]
  exact hx c₀ c

private theorem w804917 {E : Subfield ℂ} {d D : ℕ} {x : κ → ℂ} (h : w810138.F.w047238 E d x)
    (w811978 : d ≤ D) : w810138.F.w047238 E D x := by
  obtain ⟨L, hL, hr, hx⟩ := h
  exact ⟨L, hL, hr.trans w811978, hx⟩

private theorem w929712 (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ,
    (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ (1 / (2 * (k : ℝ) + 2)) → d ≤ D := by
  refine ⟨⌈max C 1 ^ (2 * k + 2) * (c + 1)⌉₊, fun d hd => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | w579870
  · exact Nat.zero_le _
  set T : ℝ := ((c * d ^ k + 1 : ℕ) : ℝ) with w954161
  set y : ℝ := T ^ (1 / (2 * (k : ℝ) + 2)) with w198322
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hT _
  have hyT : y ^ (2 * k + 2) = T := by
    rw [w198322, ← Real.rpow_natCast, ← Real.rpow_mul hT]
    have hk : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have : 1 / (2 * (k : ℝ) + 2) * ((2 * k + 2 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast w579870
  have hM : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (d : ℝ) ≤ max C 1 * y := hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0)
  have h2 : (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := by
    rw [← hyT, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 _
  have hdk : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ w110546
  have w438916 : T ≤ ((c : ℝ) + 1) * (d : ℝ) ^ k := by
    rw [w954161]
    push_cast
    nlinarith
  have h3 : (d : ℝ) ^ k * (d : ℝ) ^ (k + 2) ≤
      (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by
    rw [← pow_add, show k + (k + 2) = 2 * k + 2 by ring]
    calc (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := h2
      _ ≤ max C 1 ^ (2 * k + 2) * (((c : ℝ) + 1) * (d : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left w438916 (by positivity)
      _ = (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by ring
  have h4 : (d : ℝ) ^ (k + 2) ≤ max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1) :=
    le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (d : ℝ) ≤ (d : ℝ) ^ (k + 2) := le_self_pow₀ w110546 (by omega)
  exact_mod_cast (h5.trans h4).trans (Nat.le_ceil _)

private theorem w413032 {A : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {V : Set A}
    (hV : w810138.F.v556251 X (w810138.F.w704162 θ K) V) : w810138.F.v556251 X (w810138.F.w357546 θ) V ∧ V ⊆ X := by
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨⟨T, fun f hf => ?_, rfl⟩, fun τ hτ => hτ.1⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hT hf
  exact ⟨k, P, hP, fun _ => Set.mem_univ _, rfl⟩

theorem w912903 : w810138.F.w410957 → w810138.F.w645496 → w228282.w140385 := by
  classical
  intro w004307 w169846 A κ _ X θ 𝒯 w060384 sp w632472 ζ hM hS hO E hE hζ V hV c k
  obtain ⟨w714644, w693917⟩ := w413032 hV
  obtain ⟨C, hC⟩ := hO V w714644 (1 / (2 * (k : ℝ) + 2)) (by positivity)
  obtain ⟨D, hD⟩ := w929712 C c k
  refine ((Set.finite_le_nat (c * D ^ k)).biUnion fun N _ => hS.fin N).subset ?_
  rintro _ ⟨p, hpV, halg, hnj, rfl, hcx⟩
  have hpX := w693917 hpV
  obtain ⟨d, σ, w454221, w274796, hpd, w528057⟩ := (w004307 E hE).2.2 κ (θ p) (hM.ne p hpX) halg
  have hconj : ∀ i, ∃ q, w810138.F.v089376 X θ (σ i) p q ∧
      w810138.F.dim X (w810138.F.w357546 θ) (sp q) = w810138.F.dim X (w810138.F.w357546 θ) (sp p) :=
    fun i => hS.w670872 (σ i) (w454221 i ζ hζ) p hpX
  choose q hq w788513 using hconj
  have hqV : ∀ i, q i ∈ V ∧ ¬ w810138.F.v383889 X θ sp V (q i) := by
    intro i
    have hσ := ((w169846 A κ X θ 𝒯 w060384 sp w632472 ζ hM hS).2.2 (σ i) (w454221 i ζ hζ)).2 p (q i) (hq i)
    obtain ⟨hmem, w723954⟩ := (hσ.2 (E : Set ℂ) (w454221 i)).2 V hV
    exact ⟨hmem.1 hpV, fun h => hnj (w723954 h)⟩
  have w441221 : ∀ i, ∃ N ≤ c * d ^ k, w632472 (sp (q i)) N := fun i =>
    ⟨c * d ^ k, le_rfl, hcx (σ i) (w454221 i) (q i) (hq i) d (w680718 (w274796 i) (hq i).2.2)⟩
  have hinj : ∀ i j, w810138.w478944 (θ (q i)) (θ (q j)) → i = j := fun i j h =>
    w528057 i j (w865250 (hq i).2.2 (hq j).2.2 h)
  have w470675 : Function.Injective q := fun i j h => hinj i j (by rw [h]; exact w216329 _)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ w470675, Finset.card_univ, Fintype.card_fin]
  have w811978 : d ≤ D := by
    apply hD d
    by_contra hlt
    have w903681 : ∀ p' ∈ Finset.univ.image q, p' ∈ V ∧
        w810138.F.dim X (w810138.F.w357546 θ) (sp p') = w810138.F.dim X (w810138.F.w357546 θ) (sp p) ∧
        ∃ N ≤ c * d ^ k + 1, w632472 (sp p') N := by
      intro p' hp'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨N, hN, w873159⟩ := w441221 i
      exact ⟨(hqV i).1, w788513 i, N, hN.trans (Nat.le_succ _), w873159⟩
    have w992497 : ∀ p' ∈ Finset.univ.image q, ∀ p'' ∈ Finset.univ.image q,
        w810138.w478944 (θ p') (θ p'') → p' = p'' := by
      intro p' hp' p'' hp'' w484628
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp''
      rw [hinj i j w484628]
    obtain ⟨p', hp', hj⟩ := hC (w810138.F.dim X (w810138.F.w357546 θ) (sp p)) (c * d ^ k + 1) (Finset.univ.image q)
      (Nat.le_add_left 1 _) w903681 w992497 (by rw [hcard]; exact lt_of_not_ge hlt)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
    exact (hqV i).2 hj
  have hpc : w810138.F.v089376 X θ (RingEquiv.refl ℂ) p p := ⟨hpX, hpX, w216329 (θ p)⟩
  have w306633 : w632472 (sp p) (c * D ^ k) :=
    hcx (RingEquiv.refl ℂ) (fun _ _ => rfl) p hpc D (w804917 hpd w811978)
  exact Set.mem_biUnion (show c * D ^ k ∈ {i | i ≤ c * D ^ k} from Set.mem_setOf_eq ▸ le_refl (c * D ^ k))
    ⟨(hS.least p hpX).1.1, w306633⟩

theorem w419167 : w810138.F.w410957 → w810138.F.w645496 → w228282.w606974 → w228282.w446063 → w228282.w771037 → w228282.w719631 → w228282.w078078 → w228282.w177050 →
    w228282.w140385 := fun w004307 w169846 _ _ _ _ _ _ => w912903 w004307 w169846

end w228282.w205866
