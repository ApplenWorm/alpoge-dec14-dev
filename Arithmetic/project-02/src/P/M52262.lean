import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter v861911 w919280

namespace w180751
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem w334733 (hV : w189488) (h : v230335 p f a) (h' : v230335 p f b) : a = b := by
  obtain ⟨ψ, hψ, -⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  obtain ⟨_, rfl⟩ := (hψ f b).1 h'
  rfl

theorem w582849 (hV : w189488) (h : v230335 p f a) : a ≠ 0 ↔ w784698 (v586620 p) f := by
  obtain ⟨ψ, hψ, h2⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  exact h2 _

theorem w092835 (h : f ∈ w461946 (v586620 p)) : ∃ a, v230335 p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

theorem w289981 (h : v230335 p f a) (h' : v230335 p g b) : v230335 p (f * g) (a * b) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := h'
  exact ⟨u * v, map_mul _ _ _, map_mul _ _ _⟩

theorem w797314 (h : v230335 p f a) (n : ℕ) : v230335 p (f ^ n) (a ^ n) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨u ^ n, map_pow _ _ _, map_pow _ _ _⟩

end w180751
open w180751

theorem w968674 : w643032 := by
  intro hK Φ P U a m hm w600352 hu N
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hm
  obtain ⟨d, hd⟩ := hK.w637811 _ _ P.δ P.w829620 a
  refine ⟨d + 1, N, fun E _ _ φ τ κ H hH w365541 _ => ?_⟩
  by_cases hU : v586620 φ.q ∈ U
  swap
  · exact ⟨∅, by simp, by simp, fun β η η' _ hb _ => absurd hb.1 hU⟩
  obtain ⟨t, ρ, hres⟩ := (hK.w464805 Φ E φ P.tow558414).1 (w600352 hU)
  obtain ⟨hgen, -⟩ := (hK.w464805 Φ E φ P.tow558414).2 t ρ hres
  have hV := hK.w253152
  have w219420 := P.unit _ (w600352 hU)
  obtain ⟨he, hc⟩ := div_ne_zero_iff.1 w219420.1
  obtain ⟨ε, hε⟩ := w092835 w219420.2.1
  have hε0 := (w582849 hV hε).2 w219420
  have hδ := (w582849 hV (hres.2.2 (P.δ a))).2 (hu _ hU)
  have hκ : κ ≠ 0 := fun h => w365541.1 (by rw [h, zero_smul])
  have w107972 := w289981 (hres.2.2 (P.δ a)) hε
  refine ⟨{(ρ a, ρ (P.δ a) * ε * κ, 1)}, by simp, fun z hz => ?_,
    fun β η η' hβ hb hη => ⟨_, Finset.mem_singleton_self _, Or.inr ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨?_, mul_ne_zero (mul_ne_zero hδ hε0) hκ, (hd E _ t ρ hgen hδ).2.trans d.le_succ, one_ne_zero, by simpa⟩
    refine (w365541.2 _ _ _ _ ?_ (hres.2.2 a) w107972).trans (smul_smul _ _ _)
    rw [v494048, mul_assoc, div_mul_cancel₀ _ hc]
    exact P.slope a
  · obtain ⟨u, hu1, hu2⟩ := hb.2 _ (Set.mem_insert _ _)
    obtain rfl := w334733 hV (hres.2.2 a) hu2
    obtain ⟨w, hw1, w503105⟩ := hb.2 _ (Set.mem_insert_of_mem _ rfl)
    have h1 : w * (ρ (P.δ a) * ε) ^ (m + 1) = η' * ρ a ^ m := by
      refine w334733 hV (w289981 w503105 (w797314 w107972 _)) ?_
      convert w289981 hη (w797314 hu2 m) using 1
      have := (hu _ hU).1
      rw [Nat.add_sub_cancel, mul_pow, mul_pow, div_pow]
      field_simp
    have h2 : η' * κ ^ (m + 1) * (ρ a / (ρ (P.δ a) * ε * κ)) ^ (m + 1) = w * ρ a := by
      rw [div_pow, mul_pow _ κ, ← mul_div_assoc,
        div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hδ hε0)) (pow_ne_zero _ hκ))]
      linear_combination (-κ ^ (m + 1) * ρ a) * h1
    dsimp only
    rw [h2]
    refine ⟨hβ.mono _ _ hu1, hβ.mul _ _ _ hw1 _ hu1, hβ.mono _ _ ?_⟩
    by_cases h0 : ρ a = 0
    · rwa [h0, div_zero, ← h0]
    · rwa [mul_div_cancel_right₀ _ h0]

end w439130.w285463.v296206
