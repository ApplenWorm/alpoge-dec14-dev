import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.w939117
open Module

variable {K : Type*} [Field K]

def w690019 {Z ι : Type*} (e : ℕ) (y : Z → ι → K) : Submodule K (Z → K) :=
  Submodule.span K (Set.range fun (w : Fin e → ι) (z : Z) => ∏ s, y z (w s))

instance fin {Z ι : Type*} [Finite ι] (e : ℕ) (y : Z → ι → K) : FiniteDimensional K (w690019 e y) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

theorem v207764 {ι κ : Type*} [Fintype ι] [Finite κ] [Infinite K] (v : κ → ι → K) (w573381 : ∀ k, v k ≠ 0) :
    ∃ c : ι → K, ∀ k, ∑ i, c i * v k i ≠ 0 := by
  classical
  cases nonempty_fintype κ
  let P : MvPolynomial ι K := ∏ k, ∑ i, MvPolynomial.X i * MvPolynomial.C (v k i)
  have hP : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ h => ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (w573381 k)
    have := congrArg (MvPolynomial.eval (Pi.single i 1)) h
    simp [Pi.single_apply] at this
    exact hi this
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x P ≠ 0 := by
    by_contra h
    push_neg at h
    exact hP (MvPolynomial.funext fun x => by simpa using h x)
  refine ⟨x, fun k => ?_⟩
  have := (Finset.prod_ne_zero_iff.mp (by simpa [P, map_prod] using hx)) k (Finset.mem_univ _)
  simpa [map_sum] using this

theorem w589983 {Z ι : Type*} [Fintype ι] [Infinite K] (y : Z → ι → K) (hy : ∀ z, y z ≠ 0)
    (V W : Submodule K (Z → K)) [FiniteDimensional K V] [FiniteDimensional K W]
    (hW : ∀ c : ι → K, V.map (LinearMap.mulLeft K (fun z => ∑ i, c i * y z i)) ≤ W) :
    finrank K V ≤ finrank K W := by
  classical
  let g : Z → Module.Dual K V := fun z => (LinearMap.proj z).comp V.subtype
  obtain ⟨b, hbs, w477261, hli⟩ := exists_linearIndependent K (Set.range g)
  haveI : Finite b := hli.finite_of_isNoetherian
  have w167635 : ∀ φ : b, ∃ z, g z = φ := fun φ => hbs φ.2
  choose pt w167635 using w167635
  obtain ⟨c, hc⟩ := v207764 (fun φ : b => y (pt φ)) (fun φ => hy _)
  let μ : V →ₗ[K] W := LinearMap.codRestrict W
    ((LinearMap.mulLeft K (fun z => ∑ i, c i * y z i)).domRestrict V)
    (fun f => hW c (Submodule.mem_map_of_mem f.2))
  refine LinearMap.finrank_le_finrank_of_injective (f := μ) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  have h0 : ∀ z, (∑ i, c i * y z i) * (f : Z → K) z = 0 := fun z => by
    have := congrArg (fun u : W => (u : Z → K) z) hf
    simpa [μ] using this
  have hb : ∀ φ ∈ b, φ f = 0 := by
    intro φ hφ
    have e : g (pt ⟨φ, hφ⟩) = φ := w167635 ⟨φ, hφ⟩
    rw [← e]
    exact (mul_eq_zero.mp (h0 _)).resolve_left (hc ⟨φ, hφ⟩)
  have w217862 : Submodule.span K b ≤ LinearMap.ker (Module.Dual.eval K V f) :=
    Submodule.span_le.mpr fun φ hφ => by simpa using hb φ hφ
  ext z
  have hz : g z ∈ Submodule.span K b := by
    rw [w477261]
    exact Submodule.subset_span ⟨z, rfl⟩
  have := w217862 hz
  simpa [g] using this

theorem w881154 {Z ι : Type*} [Fintype ι] [Infinite K] (y : Z → ι → K) (hy : ∀ z, y z ≠ 0) [Nonempty Z]
    (e : ℕ) : 0 < finrank K (w690019 e y) ∧ finrank K (w690019 e y) ≤ finrank K (w690019 (e + 1) y) ∧
      finrank K (w690019 e y) ≤ (e + 1) ^ Fintype.card ι := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨z0⟩ := ‹Nonempty Z›
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hy z0)
    refine Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨fun z => ∏ s : Fin e, y z ((fun _ => i) s), Submodule.subset_span ⟨fun _ => i, rfl⟩⟩, fun h => ?_⟩
    have := congrArg (fun f : w690019 e y => (f : Z → K) z0) h
    exact pow_ne_zero e hi (by simpa [Finset.prod_const] using this)
  · refine w589983 y hy _ _ fun c => ?_
    unfold w690019
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    have : LinearMap.mulLeft K (fun z => ∑ i, c i * y z i) (fun z => ∏ s : Fin e, y z (w s)) =
        ∑ i, c i • (fun z => ∏ s : Fin (e + 1), y z ((Fin.cons i w : Fin (e + 1) → ι) s)) := by
      funext z
      simp [Fin.prod_univ_succ, Finset.sum_apply, Finset.sum_mul, mul_assoc]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · let gen : (ι → Fin (e + 1)) → Z → K := fun c z => ∏ i, y z i ^ (c i : ℕ)
    have hle : w690019 e y ≤ Submodule.span K (Set.range gen) := by
      unfold w690019
      apply Submodule.span_mono
      rintro _ ⟨w, rfl⟩
      refine ⟨fun i => ⟨(Finset.univ.filter fun s => w s = i).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩, ?_⟩
      funext z
      simp only [gen]
      rw [← Finset.prod_fiberwise Finset.univ w (fun s => y z (w s))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_congr rfl (g := fun _ => y z i) (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),
        Finset.prod_const]
    haveI : FiniteDimensional K (Submodule.span K (Set.range gen)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range _)
    calc finrank K (w690019 e y) ≤ finrank K (Submodule.span K (Set.range gen)) :=
          LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion hle)
            (Submodule.inclusion_injective hle)
      _ ≤ Fintype.card (ι → Fin (e + 1)) := finrank_range_le_card gen
      _ = (e + 1) ^ Fintype.card ι := by simp

theorem w251543 (r : ℕ → ℕ) (N J : ℕ) (hN : 0 < N) (h0 : 0 < r 0) (w513829 : r (J * N) < 2 ^ J) :
    ∃ i < J * N, N * r (i + 1) ≤ (N + 1) * r i := by
  by_contra h
  push_neg at h
  have key : ∀ t ≤ J * N, (N + 1) ^ t * r 0 ≤ N ^ t * r t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := h t (by omega)
      calc (N + 1) ^ (t + 1) * r 0 = (N + 1) * ((N + 1) ^ t * r 0) := by ring
        _ ≤ (N + 1) * (N ^ t * r t) := Nat.mul_le_mul_left _ h1
        _ = N ^ t * ((N + 1) * r t) := by ring
        _ ≤ N ^ t * (N * r (t + 1)) := Nat.mul_le_mul_left _ h2.le
        _ = N ^ (t + 1) * r (t + 1) := by ring
  have w928390 : ∀ t, N ^ t * (N + t) ≤ (N + 1) ^ t * N := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc N ^ (t + 1) * (N + (t + 1)) ≤ N ^ t * (N + t) * (N + 1) := by
            have : N ^ (t + 1) * (N + (t + 1)) + N ^ t * t = N ^ t * (N + t) * (N + 1) := by ring
            exact Nat.le.intro this
        _ ≤ (N + 1) ^ t * N * (N + 1) := Nat.mul_le_mul_right _ ih
        _ = (N + 1) ^ (t + 1) * N := by ring
  have two : 2 * N ^ N ≤ (N + 1) ^ N := by
    have h3 : 2 * N ^ N * N ≤ (N + 1) ^ N * N := by
      calc 2 * N ^ N * N = N ^ N * (N + N) := by ring
        _ ≤ (N + 1) ^ N * N := w928390 N
    exact Nat.le_of_mul_le_mul_right h3 hN
  have w641148 : 2 ^ J * N ^ (J * N) ≤ (N + 1) ^ (J * N) := by
    calc 2 ^ J * N ^ (J * N) = (2 * N ^ N) ^ J := by rw [mul_pow, ← pow_mul, mul_comm N J]
      _ ≤ ((N + 1) ^ N) ^ J := Nat.pow_le_pow_left two J
      _ = (N + 1) ^ (J * N) := by rw [← pow_mul, mul_comm N J]
  have k := key (J * N) le_rfl
  have h4 : 2 ^ J * N ^ (J * N) ≤ N ^ (J * N) * r (J * N) :=
    calc 2 ^ J * N ^ (J * N) = 2 ^ J * N ^ (J * N) * 1 := (mul_one _).symm
      _ ≤ 2 ^ J * N ^ (J * N) * r 0 := Nat.mul_le_mul_left _ h0
      _ ≤ (N + 1) ^ (J * N) * r 0 := Nat.mul_le_mul_right _ w641148
      _ ≤ N ^ (J * N) * r (J * N) := k
  have hpos : 0 < N ^ (J * N) := pow_pos hN _
  have h5 : N ^ (J * N) * 2 ^ J ≤ N ^ (J * N) * r (J * N) := by
    calc N ^ (J * N) * 2 ^ J = 2 ^ J * N ^ (J * N) := Nat.mul_comm _ _
      _ ≤ _ := h4
  exact absurd w513829 (not_lt.mpr (Nat.le_of_mul_le_mul_left h5 hpos))

end w249175.P.w939117
