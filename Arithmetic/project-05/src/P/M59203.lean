module
public import P.M68782

@[expose] public section

noncomputable section

namespace w387988

open Polynomial Finset Filter

private theorem w552936 (f : ℤ[X]) (x : Fin 1 → ℤ) :
    MvPolynomial.eval x (w451477 f) = f.eval (x 0) := by
  rw [w451477, Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X,
    show (MvPolynomial.eval x).comp (algebraMap ℤ (MvPolynomial (Fin 1) ℤ)) = RingHom.id ℤ
      from RingHom.ext_int _ _, Polynomial.eval₂_id]

private theorem w700787 (a b : Fin 1 → ℤ) (s : Finset ℤ)
    (hs : ∀ m, m ∈ s ↔ a 0 ≤ m ∧ m ≤ b 0) (P : (Fin 1 → ℤ) → Prop) (Q : ℤ → Prop)
    {hP : DecidablePred P} {hQ : DecidablePred Q} (hPQ : ∀ x, P x ↔ Q (x 0)) :
    #{x ∈ Icc a b | P x} = #{m ∈ s | Q m} := by
  refine Finset.card_bij (fun x _ => x 0) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨(hs _).2 ⟨Pi.le_def.1 hx.1.1 0, Pi.le_def.1 hx.1.2 0⟩, (hPQ x).1 hx.2⟩
  · intro x _ y _ h
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  · intro m hm
    simp only [Finset.mem_filter] at hm
    have hm' := (hs m).1 hm.1
    refine ⟨fun _ => m, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc, Pi.le_def]
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, (hPQ _).2 hm.2⟩
    · rw [Subsingleton.elim i 0]
      exact hm'.1
    · rw [Subsingleton.elim i 0]
      exact hm'.2

private theorem w186013 (a b : Fin 1 → ℤ) (s : Finset ℤ)
    (hs : ∀ m, m ∈ s ↔ a 0 ≤ m ∧ m ≤ b 0) : #(Icc a b) = #s := by
  classical
  simpa using w700787 a b s hs (fun _ => True) (fun _ => True) (hP := inferInstance)
    (hQ := inferInstance) (fun _ => Iff.rfl)

private theorem w111342 (f : ℤ[X]) (q : ℕ) :
    w019881 (w451477 f) q = w073897 f q := by
  unfold w019881 w073897
  rw [w700787 _ _ ((range q).map Nat.castEmbedding) ?_ _
      (fun m => (q : ℤ) ∣ f.eval m) (fun x => by rw [w552936]),
    Finset.filter_map, Finset.card_map]
  · rfl
  · intro m
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, Pi.zero_apply]
    constructor
    · rintro ⟨n, hn, rfl⟩
      omega
    · intro h
      exact ⟨m.toNat, by omega, by omega⟩

private theorem w573505 (f : ℤ[X]) (k : ℕ) :
    w491412 (w451477 f) k = w378734 f k := by
  unfold w491412 w659851 w008802 w378734
  simp only [w111342, mul_one]

private theorem w768483 (f : ℤ[X]) (hf : w431652 f) :
    w791867 (w451477 f) := by
  intro η hη δ hδ
  obtain ⟨z, X₀, hX⟩ := hf (η / 2) (by positivity) δ hδ
  refine ⟨z, max X₀ 2, fun X hX' a b hab => ?_⟩
  obtain ⟨ha, hb, w910240⟩ := hab 0
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX'
  have w081591 : 0 ≤ X ^ η := Real.rpow_nonneg (by linarith) _
  have hba : 0 ≤ b 0 - a 0 := by exact_mod_cast le_trans w081591 w910240
  set H : ℕ := (b 0 - (a 0 - 1)).toNat with hH
  have w329695 : (H : ℤ) = b 0 - (a 0 - 1) := Int.toNat_of_nonneg (by omega)
  have w388477 : (H : ℝ) = (b 0 : ℝ) - a 0 + 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) w329695
    push_cast at this
    linarith
  have w462571 : (X + 1) ^ (η / 2) ≤ X ^ η := by
    have hsq : (X ^ 2) ^ (η / 2) = X ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    rw [← hsq]
    exact Real.rpow_le_rpow (by linarith) (by nlinarith) (by positivity)
  have w725415 := hX (X + 1) (by linarith [le_max_left X₀ 2]) (a 0 - 1) H
    (by push_cast; linarith) (by push_cast; rw [w388477]; linarith)
    (by push_cast at w910240; rw [w388477]; linarith)
  have hs : ∀ m, m ∈ Ioc (a 0 - 1) (a 0 - 1 + H) ↔ a 0 ≤ m ∧ m ≤ b 0 := by
    intro m
    simp only [Finset.mem_Ioc]
    omega
  have hcard : #(Icc a b) = H := by
    rw [w186013 a b _ hs, Int.card_Ioc]
    omega
  unfold w384475
  rw [w700787 a b _ hs _ (fun m => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m)
    (fun x => by rw [w552936]), hcard]
  exact w725415

private theorem w798952 (η X₀ : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, X₀ ≤ 2 * (N : ℝ) ∧ (2 : ℝ) ^ (η / 2) + 1 ≤ (N : ℝ) ^ (η / 2) :=
  ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).eventually_ge_atTop X₀).and
    (((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _)

private theorem w955940 (f : ℤ[X]) (k : ℕ)
    (hF : w658000 (w451477 f) k) : w094732 f k := by
  intro η hη δ hδ
  obtain ⟨X₀, hX⟩ := hF (η / 2) (by positivity) δ hδ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (w798952 η X₀ hη)
  refine ⟨N₀, fun N H hN w055025 hHN => ?_⟩
  obtain ⟨w287166, w619423⟩ := hN₀ N hN
  have w082542 : (H : ℝ) ≤ N := by exact_mod_cast hHN
  have w595136 : (0 : ℝ) ≤ N := N.cast_nonneg
  have w038255 : 1 ≤ (N : ℝ) ^ (η / 2) := by
    have : (0 : ℝ) < 2 ^ (η / 2) := by positivity
    linarith
  have hsq : (N : ℝ) ^ η = (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) := by
    rw [← Real.rpow_add' w595136 (by positivity)]
    ring_nf
  have hmul : (2 * (N : ℝ)) ^ (η / 2) = (2 : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) :=
    Real.mul_rpow (by norm_num) w595136
  have w574495 : w915541 (2 * (N : ℝ)) (η / 2) (fun _ : Fin 1 => (N : ℤ) + 1)
      (fun _ : Fin 1 => (N : ℤ) + H) := by
    intro i
    refine ⟨by push_cast; linarith, by push_cast; linarith, ?_⟩
    push_cast
    rw [hmul]
    nlinarith [mul_le_mul_of_nonneg_right w619423 (by linarith : (0 : ℝ) ≤ (N : ℝ) ^ (η / 2))]
  have key := hX (2 * N) w287166 _ _ w574495
  have hs : ∀ m, m ∈ Ioc (N : ℤ) (N + H) ↔
      (fun _ : Fin 1 => (N : ℤ) + 1) 0 ≤ m ∧ m ≤ (fun _ : Fin 1 => (N : ℤ) + H) 0 := by
    intro m
    simp only [Finset.mem_Ioc]
    omega
  have hcard : #(Icc (fun _ : Fin 1 => (N : ℤ) + 1) (fun _ => (N : ℤ) + H)) = H := by
    rw [w186013 _ _ _ hs, Int.card_Ioc]
    omega
  unfold w485428 at key
  rw [w700787 _ _ _ hs _ (fun m => w074685 k (f.eval m))
    (fun x => by rw [w552936]), hcard,
    w573505] at key
  exact key

theorem w202301 : w586822 := fun f =>
  ⟨w768483 f, fun k _ => w955940 f k⟩

end w387988
