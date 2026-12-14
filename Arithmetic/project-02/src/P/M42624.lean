import P.M18579
import P.M09568
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w583836 : w748449 := by
  intro ⟨hC, hA⟩ w113497 w399071 w422377 w922230 w643445 w350212 hTop w895470 hUp L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M
    hc hσ o' M' hc'
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, -, hH, w837062, hd⟩ := w922230 L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' 0
  generalize 0 + w709880 K l = E at hH w837062
  obtain ⟨E', l', hL⟩ := w422377 L Ω K t x ht hx B hB F y hy
  choose q R w087246 nR w980156 using fun i => w113497 L Ω K t x ht hx F y hy _ (w837062 i).2.1
  have my := w581554 hx hy
  obtain ⟨S₀, hW⟩ := w643445 Ω F (σ ⊕ σ ⊕ σ) (Sum.elim (fun i => (H i).image (· i))
      (Sum.elim (fun i => (H' i).image (· i)) fun i => {1, y} * R i)) (by
    rintro (i | i | i)
    · exact ⟨(hH i).2.1, (hd i).1⟩
    · exact ⟨(w837062 i).2.1, (hd i).2⟩
    · have n := (w556082 y).mul (nR i)
      have := (hL.add _ _ (v510590 K ({1, y} * R i)) (w673287 (w556082 y)) (w673287 (nR i)) fun V _ => by
        rw [w962835, ← w633515 (w556082 y) (nR i)]).1
      rw [(hL.cl _ n).1, (hL.cl _ (nR i)).1, (hL.cl _ (w556082 y)).1] at this
      refine ⟨n, ?_⟩
      change 0 < (w269440 Ω ({1, y} * R i)).v957260
      have h1 := ((w399071 Ω F).1 _ (nR i)).2.1
      have h2 := ((w399071 Ω F).2.2 y my).2
      rw [this, v211053.w763942]
      omega)
  have w247127 : ∀ i, w386538 Ω S₀ ((H i).image (· i)) := fun i => hW (.inl i)
  have w187560 : ∀ i, w386538 Ω S₀ ((H' i).image (· i)) := fun i => hW (.inr (.inl i))
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ w247127
  obtain ⟨_, hT'⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o' G e M' hc' hσ _ H' w837062 S₀ w187560
  obtain ⟨C₂, hU⟩ := hUp L Ω K t x ht hx B hB F y hy σ S₀ _ (fun i => {1, y} * R i) fun i =>
    ⟨w187560 i, hW (.inr (.inr i)), y :: q i, fun u hu => (List.mem_cons.mp hu).elim (fun h => my u (by simp [h])) (w087246 i u),
      fun V hV => by rw [w504504, w962835, w980156 i V hV, w962835, w962835, w633515 (w556082 y) (nR i), mul_left_comm]⟩
  refine ⟨E, v510590 K S₀, 2 * |C₁ + C₂|, fun m I hI => ?_⟩
  have low : ∀ o : w078915 σ, w795810 o m I := fun o α h => ⟨(hI α).mp h, fun β hβ _ => (hI β).mpr hβ⟩
  obtain ⟨ν, U, a1, a2, a3⟩ := hT m I (low o)
  obtain ⟨ν', U', w747348, w583709, -⟩ := hT' m I (low o')
  obtain ⟨_, p, hp⟩ := (w350212 L Ω K t x ht hx F W σ o G e M hc m I).1.w582376
  obtain ⟨_, _, -, -, -, k⟩ := w895470 L Ω K t x ht hx B hB F y hy _ I _ p _ ν' U' (hp _) w747348
  have le := (k fun α => (w861371 w399071 hL w247127 hσ.some α.1).w118672 hB (w632432 hH S₀ ((hI α).mp α.2))).1
  clear k hp p
  obtain ⟨_, p, hp⟩ := (w350212 L Ω K t x ht hx F W σ o' G e M' hc' m I).1.w582376
  obtain ⟨ν₁, U₁, -, e2, w456038, k⟩ := w895470 L Ω K t x ht hx B hB F y hy _ I _ p _ ν U (hp _) a1
  have s' := fun α : I => w632432 w837062 S₀ ((hI α).mp α.2)
  obtain ⟨le', full⟩ := k fun α => (w861371 w399071 hL w187560 hσ.some α.1).w118672 hB (s' α)
  have w475049 : w180682 ν U ≤ ∑ α : I, (v580090 Ω y B (mono M' α + (v510590 K S₀ + (m : ℚ) • E))
      (mono M' α + (v510590 K S₀ + (m : ℚ) • E)) / 2 + C₂ * (m + 1)) := by
    rw [e2]
    refine Finset.sum_le_sum fun α _ => ?_
    have := hU α.1 _ _ ((w456038 α).1.w118672 (s' α)) ((full (by linarith) α).trans ((s' α).v957874.v153280 hB))
    rw [(s' α).v957874.v580090 hB (s' α).v957874, ← (hI α).mp α.2]
    push_cast
    exact this
  have w240417 : ∀ (M : σ → v445937 K), ∑ α ∈ I, B (mono (fun i => M i + E) α + v510590 K S₀) (mono (fun i => M i + E) α + v510590 K S₀) =
      ∑ α : I, B (mono M α + (v510590 K S₀ + (m : ℚ) • E)) (mono M α + (v510590 K S₀ + (m : ℚ) • E)) := fun M => by
    rw [← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun α _ => by rw [w810414, (hI α).mp α.2, add_assoc, add_comm (v510590 K S₀)]
  rw [w240417, w240417]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at w475049
  simp only [v580090] at a3 w475049
  rw [← Finset.sum_div, ← Finset.mul_sum] at a3 w475049
  have d1 := v625252 hC hx hy
  have w560602 : (C₁ + C₂) * (m + 1) * I.card ≤ |C₁ + C₂| * (m + 1) * I.card := by gcongr; exact le_abs_self _
  have w531508 : 0 ≤ |C₁ + C₂| * (m + 1) * I.card := by positivity
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le d1)
  nlinarith [mul_le_mul_of_nonneg_right d1 w531508]

theorem w143096 {K σ : Type} [Field K] [Fintype σ] (B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ) (M : σ → v445937 K) (α : σ →₀ ℕ) :
    B (mono M α) (mono M α) = ∑ i, ∑ j, α i * α j * B (M i) (M j) := by
  rw [mono, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [Nat.cast_smul_eq_nsmul]; ring

theorem w615255 : w825088 := by
  intro w437969 w925393 hComp L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc'
  have := hx.closed
  rcases isEmpty_or_nonempty σ with _ | hσ
  · simp
  obtain ⟨E, D, C, h⟩ := hComp L Ω K t x ht hx B hB W σ o G e M hc hσ o' M' hc'
  have s := (w437969 L Ω K t x ht hx W σ o G e M hc o' M' hc').v957874
  obtain ⟨c, c0, hb⟩ := w929189 (B D) fun i => M i + E
  obtain ⟨c', w090228, hb'⟩ := w929189 (B D) fun i => M' i + E
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Fintype.card σ := ⟨_, rfl⟩
  have w288486 : 1 ≤ ρ := by rw [hρ]; exact_mod_cast Fintype.card_pos
  have e1 : ∑ i, ∑ j, B (M i + E) (M j + E) = ∑ i, ∑ j, B (M' i + E) (M' j + E) := by
    have := s.add (w900565.rfl (D := ∑ _i : σ, E))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at this
    have := this.both hB this
    rw [LinearMap.map_sum₂, LinearMap.map_sum₂] at this
    simpa only [map_sum] using this
  have e2 : ∀ M : σ → v445937 K, ∑ i, B (M i + E) (M i + E) = ∑ i, B (M i) (M i) + 2 * B E (∑ i, M i) + ∑ _i : σ, B E E :=
    fun M => by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [map_add, LinearMap.add_apply, hB.symm (M i) E]; ring
  by_contra hn
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∑ i, B (M i) (M i) - ∑ i, B (M' i) (M' i) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (ρ * (ρ + 1) * (|C| + 2 * c + 2 * c') / δ)
  rw [div_lt_iff₀ δ0] at hm
  obtain ⟨I, hI⟩ : ∃ I : Finset (σ →₀ ℕ), ∀ α, α ∈ I ↔ ∑ i, α i = m :=
    ⟨Finset.finsuppAntidiag Finset.univ m, fun α => by simp⟩
  have w648101 : (0 : ℝ) < I.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨Finsupp.single hσ.some m, (hI _).mpr (by simp [Finsupp.single_apply])⟩
  have k : ∑ α ∈ I, B (mono (fun i => M i + E) α) (mono (fun i => M i + E) α) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α) (mono (fun i => M' i + E) α) + (|C| + 2 * c + 2 * c') * (m + 1) * I.card := by
    have h1 := h m I hI
    simp only [map_add, LinearMap.add_apply, hB.symm _ D, Finset.sum_add_distrib] at h1
    have a1 := Finset.card_nsmul_le_sum I (fun α => B D (mono (fun i => M i + E) α)) (-(c * m)) fun α hα => by
      rw [← (hI α).mp hα]; exact (abs_le.mp (hb α)).1
    have a2 := Finset.sum_le_card_nsmul I (fun α => B D (mono (fun i => M' i + E) α)) (c' * m) fun α hα => by
      rw [← (hI α).mp hα]; exact (abs_le.mp (hb' α)).2
    have a3 : C * (m + 1) * I.card ≤ |C| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    rw [nsmul_eq_mul] at a1 a2
    nlinarith [mul_nonneg c0 w648101.le, mul_nonneg w090228 w648101.le]
  simp only [w143096] at k
  have k' := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ ρ * (ρ + 1))
  rw [mul_add (ρ * (ρ + 1)), w925393 σ m I hI _ ρ hρ, w925393 σ m I hI _ ρ hρ, e1, e2, e2, s.right hB] at k'
  have m0 : (0 : ℝ) ≤ m := by positivity
  have w475049 : I.card * (m * (m + ρ) * δ) ≤ I.card * (ρ * (ρ + 1) * (|C| + 2 * c + 2 * c') * (m + 1)) := by
    rw [hδ]; linarith
  have w303567 := le_of_mul_le_mul_left w475049 w648101
  nlinarith [mul_lt_mul_of_pos_right hm (by positivity : (0 : ℝ) < m + 1), mul_nonneg (mul_nonneg m0 δ0.le) (sub_nonneg.mpr w288486)]

end w439130.w893729.w657597
