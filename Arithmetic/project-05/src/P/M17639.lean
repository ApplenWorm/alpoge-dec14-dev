module
public import P.M06618
public import P.M01450
public import P.M23403
public import P.M08967

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial NumberField

theorem w029809 (hH : w860407) (hS : w954789) (hC : w188367) (hE : w783681)
    (hT : w253928) (hR : w049638) (hQ : w057223) {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n)
    (hF : w439130.w000119.w706379 1 (n + 1) δ A) : w573000 n δ A := by
  intro g hg hsep B hB a b hab w713276 w125360
  have hb : b ≠ 0 := left_ne_zero_of_mul w713276
  have key := hF ℚ (Module.finrank_self ℚ) (w023032 g) (hg ▸ hH g) (hS g (hg ▸ hn) hsep) B (hC g B hB)
    (a : 𝓞 ℚ) (b : 𝓞 ℚ) (hQ.2 b hb) (by rw [hE]; exact hQ.2 _ w713276)
    (by rw [hQ.1, hR a b hab hb]; exact w125360)
  rw [hR a b hab hb] at key
  have hc := hT (n + 1) (w023032 g) a b _ hab w713276 (hE g a b)
  push_cast at key
  linarith

theorem w481294 (hS : w751630) (h3 : w845796) (hW : w053390) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hL : w573000 (3 * f.natDegree) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (w233150 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - w042680 f.natDegree A) := by
  obtain ⟨l₀, hl⟩ := hS f hsep
  obtain ⟨M, hM⟩ := h3 f A l₀ hsep hr hL hl
  have hη : 0 < w042680 f.natDegree A := by unfold w042680; positivity
  have w527486 : w042680 f.natDegree A ≤ 1 / 2 := (w863581 hr).trans (by norm_num)
  obtain ⟨C, hC⟩ := hW (w676905 f) _ l₀ M hη w527486 hM
  exact ⟨C, fun X => hC X⟩
where
  w863581 {r : ℕ} {A : ℝ} (hr : 1 ≤ r) : w042680 r A ≤ 1 / 8 := by
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have w376869 : (8 : ℝ) ≤ 8 * r * (|A| + 1) := by nlinarith [abs_nonneg A]
    unfold w042680
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

theorem w133728 (hH : w860407) (hS : w954789) (hC : w188367) (hE : w783681)
    (hT : w253928) (hR : w049638) (hQ : w057223) (w962639 : w751630) (h3 : w845796) (hW : w053390)
    {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : w439130.w000119.w706379 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (w233150 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - w042680 f.natDegree A) :=
  w481294 w962639 h3 hW hsep hr (w029809 hH hS hC hE hT hR hQ (by omega) hF)

theorem w395221 (hH : w860407) (hS : w954789) (hC : w188367) (hE : w783681)
    (hT : w253928) (hR : w049638) (hQ : w057223) (w962639 : w751630) (h3 : w845796) (hW : w053390)
    (hM : w771062) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {k : ℕ}
    (hk : 2 ≤ k) {A : ℝ} (hF : w439130.w000119.w706379 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(w341782 f k X : ℝ) - w651094 f k * X| ≤ C * (X : ℝ) ^ (1 - w042680 f.natDegree A / 2) :=
  hM f k _ hsep hr hk (by unfold w042680; positivity) (w481294.w863581 hr)
    (w133728 hH hS hC hE hT hR hQ w962639 h3 hW hsep hr hF)

theorem w419111 (hH : w860407) (hS : w954789) (hC : w188367)
    (hE : w783681) (hT : w253928) (hR : w049638) (hQ : w057223) (w962639 : w751630) (h3 : w845796)
    (hW : w053390) (hP : w956621) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : w669161 f) {A : ℝ}
    (hF : w439130.w000119.w706379 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  hP f _ hsep hr hl (by unfold w042680; positivity) (w481294.w863581 hr)
    (w133728 hH hS hC hE hT hR hQ w962639 h3 hW hsep hr hF)

theorem w368859 (hH : w559879) (hS : w840020) (hC : w502680)
    (hE : w952074) (hT : w141758) (hB : w313880) {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1)
    (hA : 0 ≤ A) (hF : w439130.w000119.w706379 d (n + 1) δ A) : w845150 d n δ A := by
  intro F _ _ hd g hg hsep B w259668 x hx
  obtain ⟨hz, hD, hrep⟩ := hB F
  obtain ⟨a, b, hb, rfl⟩ := hrep x
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (w259668 0)
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 - δ := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_cases w125360 : A * (w439130.v896959.w627752 F + B) ≤ w351061.ht ((a : F) / b)
  · have w107972 : w439130.w000119.w009707 (w366142 g) a b ≠ 0 := by
      intro h0
      have h1 := hE F g a b hb
      rw [h0] at h1
      have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
      have h2 : (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g ≠ 0 := mul_ne_zero (pow_ne_zero _ hb') hx
      exact h2 (by rw [← h1]; rfl)
    have key := hF F hd (w366142 g) (hg ▸ hH F g) (hS F g (by omega) hsep) B (hC F g B w259668) a b hb w107972 w125360
    have ht := hT F g a b hb hx
    rw [hg] at ht
    push_cast at key
    have : 0 ≤ ((n : ℝ) - 1 - δ) * A * (w439130.v896959.w627752 F + B) := by positivity
    linarith
  · have h2 : ((n : ℝ) - 1 - δ) * w351061.ht ((a : F) / b) ≤ ((n : ℝ) - 1 - δ) * (A * (w439130.v896959.w627752 F + B)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp w125360)) hn'
    have := hz g ((a : F) / b)
    linarith

theorem w476180 (hH : w860407) (hS : w954789) (hC : w188367)
    (hE : w783681) (hT : w253928) (hR : w049638) (hQ : w057223) (w962639 : w751630) (h3 : w845796)
    (hW : w053390) (hD : w071633) (hA : w954995) (w830237 : w140432) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : w439130.w000119.w706379 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (w669161 f → 0 < c) ∧ Filter.Tendsto (w266493 f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (w953880 f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) := by
  obtain ⟨c, h1, h2⟩ := hD w830237 f _ hsep hr (by unfold w042680; positivity) (w481294.w863581 hr)
    (w133728 hH hS hC hE hT hR hQ w962639 h3 hW hsep hr hF)
  refine ⟨c, fun hl => ?_, h1, h2⟩
  obtain ⟨c₀, hc₀, hle⟩ := hA f hsep hr hl
  have hpos : ∀ z, 0 < ((w920495 z).totient : ℝ) := fun z => by
    have : 0 < w920495 z := pow_pos (primorial_pos z) 2
    exact_mod_cast Nat.totient_pos.mpr this
  have w112245 : ∀ z, c₀ ≤ w266493 f z := fun z => by
    unfold w266493
    rw [le_div_iff₀ (hpos z)]
    exact hle z
  exact lt_of_lt_of_le hc₀ (ge_of_tendsto' h1 w112245)

end w439130.w859866
