import P.M55655
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.G
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem w696644 {Λ : Set (w662671 g ℤ)} {y : w662671 g ℤ} (h : y ∈ Λ) : w678029 y ∈ w869456 Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem w237358 {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (w662671 g ℤ)} (f : w662671 g ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (w678029 y) ∈ U) : ∀ y ∈ w869456 Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem w869499 {Λ Λ' : Set (w662671 g ℤ)} {P Q : w662671 g ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ w869456 Λ, w678029 P * y * w678029 Q ∈ w869456 Λ' :=
  w237358 (LinearMap.mulRight ℝ (w678029 Q) ∘ₗ LinearMap.mulLeft ℝ (w678029 P)) _ fun y hy => by
    have := w696644 (h y hy)
    rwa [w064635, w064635] at this
theorem w429367 (y z : w662671 g ℤ) : ((w067630 y z : ℤ) : ℝ) = w067630 (w678029 y) (w678029 z) := by
  have w513829 : ∀ i j, ((J (Fin g) ℤ i j : ℤ) : ℝ) = J (Fin g) ℝ i j := by
    rintro (i | i) (j | j) <;> simp [J, one_apply]
  have hW : w678029 (w930260 g ℤ) = w930260 g ℝ := by ext p q; simp [w678029, w930260, kroneckerMap_apply, w513829]
  have e : w067630 (w678029 y) (w678029 z) = (w678029 (y * w930260 g ℤ * zᵀ * w930260 g ℤ)).trace := by
    rw [w064635, w064635, w064635, hW]; rfl
  rw [e]; simp [w067630, trace, w678029]
theorem w953059 {n : Type} [Fintype n] {b : ℝ} {x : Matrix n n ℝ} (h : w488775 b x) : |x.trace| ≤ Fintype.card n * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun c _ => h c c).trans (by simp))
theorem w052647 : w488775 1 (w930260 g ℝ) := by
  have h : w488775 1 (J (Fin g) ℝ) := by simpa using w997412 (g := g) w136660
  exact w006661 (w677139 h h) (by norm_num)

theorem w618014 : w695368 := fun w602365 t2 w823203 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, w823203⟩ := w823203 g
  set P : ℕ := Fintype.card (w613553 g × w613553 g) with hP
  obtain ⟨c, hc⟩ := w021302 ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, w087246, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := w823203 𝔩 τ N v hn hp
  let φ : Module.End ℝ (w662671 g ℝ) := LinearMap.mulRight ℝ (w678029 v) - LinearMap.mulLeft ℝ (w678029 v)
  have hφ : ∀ y, φ y = y * w678029 v - w678029 v * y := fun _ => rfl
  have hφ' : ∀ y, φ (w678029 y) = w678029 (y * v - v * y) := fun y => by rw [w902903, w064635, w064635, hφ]
  have cm : Commute (w387423 (w040329 τ) (w040329 τ)) φ := by
    ext1 y
    rw [w775884] at d0
    simp only [Module.End.mul_apply, w775884, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : w869456 (Set.range x) = Submodule.span ℝ (Set.range fun i => w678029 (x i)) := by
    rw [w869456, ← Set.range_comp]; rfl
  let w985113 : Matrix (Fin n) (Fin n) ℤ := of fun i j => w067630 (x i) (x j)
  let w195340 : Matrix (Fin n) (Fin n) ℤ := of fun i j => w067630 (x i * v - v * x i) (x j * v - v * x j)
  have := w602365 _ (w283160 (w930260 g ℝ) (w930260 g ℝ)) (w179415 (w040329 τ)) φ n (fun i => w678029 (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix w985113) ((Int.castRingHom ℝ).mapMatrix w195340)
    (fun u w => (w087246 u w).trans ((w811561 (w777029 hH.inv.posSemidef) (w777029 hH.posSemidef) _ _).trans (w087246 w u).symm))
    (fun u hu => (w379283 hH.inv hH hu).trans_eq (w087246 u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := w696644 (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [w179415, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨w429367 _ _, by rw [hφ', hφ']; exact w429367 _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact w237358 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix w985113).adjugate * (Int.castRingHom ℝ).mapMatrix w195340).trace =
      ((w985113.adjugate * w195340).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(w985113.adjugate * w195340).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix w985113 i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := w953059 (w267958 (w267958 (w267958 (w001993.2 (hx i)) w052647) (w292773 (w001993.2 (hx j)))) w052647)
      refine ((congrArg abs (w429367 (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => w899084 _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => w307545 (w307545 (w307545 (hl i) _) _) _ p p

theorem w318737 (l1 : v804937) {τ τ' : w300491 g} (h : τ ∈ w499241 g) (h' : τ' ∈ w499241 g) (e : w040329 τ * w040329 τ' = w040329 τ' * w040329 τ) :
    τ = τ' := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ h
  obtain ⟨w747348, -, w462446, -⟩ := (l1 g).1 τ' h'
  refine (l1 g).2.1 h h' (sub_eq_zero.1 ((a3.add w462446).isUnit.mul_left_cancel ?_))
  unfold w814766
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * w747348 - J (Fin g) ℝ * a1 + J (Fin g) ℝ * e

theorem w658843 : w450993 := fun l1 w079641 _ g => ⟨fun _ h _ h' => w318737 l1 h h', fun G _ ρ 𝒯 F => by
  have w884758 : ∀ {X : Type} [TopologicalSpace X] (f : (Bool → w300491 g) → X) (C : Set X),
      ContinuousOn f {τ | ∀ j, τ j ∈ w499241 g} → Set.MapsTo f 𝒯 C →
      ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ w499241 g}, f τ ∈ closure C :=
    fun f C hf hm τ hτ => ((hf τ hτ.2).mono F.mem).mem_closure hτ.1 hm
  have cc : ∀ j, ContinuousOn (fun τ : Bool → w300491 g => w040329 (τ j)) {τ | ∀ j, τ j ∈ w499241 g} := fun j =>
    (l1 g).2.2.1.comp (continuous_apply j).continuousOn fun τ h => h j
  have w032096 : Continuous (w411305 : v460876 g ℝ → w662671 g ℝ) := (w447472 ℝ).continuous_of_finiteDimensional
  refine ⟨⟨fun τ h => h.2, fun γ τ h => ⟨?_, fun j => (w982188 w079641 _ (h.2 j)).1⟩,
    F.conn.subset_closure (fun τ h => ⟨subset_closure h, F.mem τ h⟩) Set.inter_subset_left, F.four,
    fun i j Λ hΛ τ h τ' h' y hy => ?_, fun j => ?_⟩, fun i j Λ hΛ τ h y hy hD γ => ?_⟩
  · refine w884758 (fun τ j => v089970 (ρ j γ).1 (τ j)) 𝒯 (continuousOn_pi.2 fun j => ?_) (F.w006465 γ) τ h
    simp only [(w079641 g).1]
    exact ((w079641 g).2.2.2 _ ((w079641 g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
  · obtain ⟨τ₁, h₁⟩ := closure_nonempty_iff.1 ⟨τ, h.1⟩
    have k : ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ w499241 g},
        w387423 (w040329 (τ j) - w040329 (τ₁ j)) (w040329 (τ i) - w040329 (τ₁ i)) y ∈ w869456 Λ := fun τ h => by
      have := w884758 (fun τ => w411305 (w040329 (τ j) - w040329 (τ₁ j)) * y - y * w411305 (w040329 (τ i) - w040329 (τ₁ i))) (w869456 Λ)
        (((w032096.comp_continuousOn ((cc j).sub continuousOn_const)).mul continuousOn_const).sub
          (continuousOn_const.mul (w032096.comp_continuousOn ((cc i).sub continuousOn_const))))
        (fun τ h => F.key i j Λ hΛ τ h τ₁ h₁ y hy) τ h
      rwa [(w869456 Λ).closed_of_finiteDimensional.closure_eq] at this
    have := sub_mem (k τ h) (k τ' h')
    rwa [← LinearMap.sub_apply, ← w769228, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  · obtain ⟨Z, h1, h2⟩ := F.split j
    refine ⟨Z, h1, fun U hU τ h x hx => ?_⟩
    have := w884758 (fun τ => (w040329 (τ j) - Z) * x - x * (w040329 (τ j) - Z)) U
      ((((cc j).sub continuousOn_const).mul continuousOn_const).sub
        (continuousOn_const.mul ((cc j).sub continuousOn_const))) (fun τ h => h2 U hU τ h x hx) τ h
    rwa [U.closed_of_finiteDimensional.closure_eq] at this
  · have k := add_mem (F.key i j Λ hΛ _ (F.w006465 γ⁻¹ τ h) τ h _ (w696644 hy)) hD
    rw [w769228, LinearMap.sub_apply, sub_add_cancel, (w982188 w079641 _ (F.mem τ h j)).2, (w982188 w079641 _ (F.mem τ h i)).2,
      map_inv, map_inv] at k
    have := w869499 (hΛ γ) _ k
    rwa [← w177758, w571660, w571660, ← w064635, ← w064635] at this⟩

end w810138.w527224.G
