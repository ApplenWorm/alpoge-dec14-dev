import P.M28699

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
open w830469 in
theorem w029238 : w830469 := by
  intro _ w201916 F _ _ ι κ Φ Ψ _ n k c H q i hk hΦ hq hi1 w264240 w802658
  classical
  set L : ℝ := Real.log q with w842274
  have w094685 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) w094685
  have w203211 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have w317100 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast w802658
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ : 40 ≤ c.θ := H.small.2.1
  have w935669 : L ≤ i * L := by nlinarith
  have w258792 : c.θ ≤ 2 * (i * L) := by nlinarith
  obtain ⟨hfl, hE, hw⟩ := c.size
  obtain ⟨w777573, -, hM, hU, -⟩ := H.small
  obtain ⟨w843004, ⟨U', hU'⟩, ⟨M', hM'⟩, hy'⟩ := H.flat
  have w416294 : H.U ≠ 0 := H.ne.2.1
  have w605702 : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have w861066 : k ≤ k ^ 3 := by nlinarith [Nat.one_le_pow 2 k (by omega)]
  have w804199 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w076789 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := w605702 f; omega
  have hK2 : 3 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have w146636 : 3 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have w376717 : 3 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith
  have w053404 : (27 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have w156710 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have w905518 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have w939143 : (c.E : ℝ) ≤ k := by exact_mod_cast hE
  have w199635 : ∀ f, (c.lam f : ℝ) ≤ (k : ℝ) ^ 2 := fun f => by exact_mod_cast w605702 f
  have w905033 : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hΦ
  set w094317 : ℕ := ⌈w168457 H.U / L⌉₊ with w084976
  have w367630 : w168457 H.U ≤ w094317 * L := by
    have := Nat.le_ceil (w168457 H.U / L)
    rwa [div_le_iff₀ hL] at this
  have w526632 : (w094317 : ℝ) * L ≤ w168457 H.U + L := by
    have h := Nat.ceil_lt_add_one (div_nonneg (w830469.w779849 H.U) hL.le)
    have := mul_lt_mul_of_pos_right h hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at this
    linarith
  set e0 : ℕ := 60 * k ^ 4 * i with w914518
  have he0 : (e0 : ℝ) * L = 60 * (k : ℝ) ^ 4 * (i * L) := by rw [w914518]; push_cast; ring
  have w965683 : (0 : ℝ) ≤ c.θ := by linarith
  have w203289 : (k : ℝ) ^ 4 * c.θ ≤ 2 * ((k : ℝ) ^ 4 * (i * L)) := by
    have := mul_le_mul_of_nonneg_left w258792 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 4); linarith
  have w392273 : 3 * ((k : ℝ) ^ 3 * c.θ) ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right w376717 w965683; linarith
  have w896231 : 3 * ((k : ℝ) ^ 2 * c.θ) ≤ (k : ℝ) ^ 3 * c.θ := by
    have := mul_le_mul_of_nonneg_right w146636 w965683; linarith
  have w588374 : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right w156710 w965683; linarith
  obtain ⟨m', w195375, w117257⟩ := w201916 F Φ H.y (H.Δ * H.U) ((q : ℤ) ^ e0) (12 * k ^ 3 * c.θ)
    (mul_ne_zero H.ne.1 w416294) H.mean
  set β : 𝓞 F := (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) + m' * (H.Δ * H.U) with w499597
  have hS : w168457 (H.Δ * H.U) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * w640820 F) ≤
      30 * (k : ℝ) ^ 4 * c.θ := by
    have h1 := w830469.w137327 H.Δ H.U
    have h2 : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ k * (12 * k ^ 3 * c.θ) :=
      mul_le_mul_of_nonneg_right w905033 (by positivity)
    have h3 : (k : ℝ) * (12 * k ^ 3 * c.θ) = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
    linarith
  have w634621 : 30 * (k : ℝ) ^ 4 * c.θ ≤ e0 * L := by rw [he0]; linarith
  have w398775 : ∀ f, w168457 (β * H.y f) ≤ e0 * L := fun f => by have := w117257 f; linarith
  have w915939 : w094317 ≤ e0 := by
    have h : (w094317 : ℝ) * L ≤ e0 * L := by linarith
    exact_mod_cast le_of_mul_le_mul_right h hL
  obtain ⟨w160042, B, w417285, w671926, hB⟩ := H.solve β
  have w157548 : ∀ f ψ, ∃ a : 𝓞 F, ψ ∈ c.use f → B f * aeval c.z (c.μ f ψ) = H.Δ * H.U * a := by
    intro f ψ
    by_cases h : ψ ∈ c.use f
    · obtain ⟨a, ha⟩ := (hB f).2.2 ψ h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using w157548
  set eT : ℕ := e0 + (10 * k ^ 3 - c.E + 1) * i with w976941
  have w087074 : c.E ≤ 10 * k ^ 3 := by omega
  have hG : ∀ f, ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) = 10 * (k : ℝ) ^ 3 - c.E - c.lam f := fun f => by
    rw [Nat.sub_sub, Nat.cast_sub (w076789 f)]; push_cast; ring
  have w251178 : (eT : ℝ) * L = e0 * L + (10 * (k : ℝ) ^ 3 - c.E + 1) * (i * L) := by
    rw [w976941]; push_cast [Nat.cast_sub w087074]; ring
  have w438896 : ∀ f, c.lam f * i ≤ eT := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := w076789 f; omega
    exact (Nat.mul_le_mul_right i h1).trans (Nat.le_add_left _ _)
  have w005126 : ∀ f, e0 ≤ eT - c.lam f * i := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := w076789 f; omega
    have := Nat.mul_le_mul_right i h1
    omega
  clear_value β eT e0 w094317 L
  obtain ⟨Y, hY⟩ : ∃ Y : Ext ι Φ Ψ → 𝓞 F, Y = Sum.elim c.z (Sum.elim ![H.U, H.M, m' * H.Δ, w160042]
      (Sum.elim (fun p : Φ × Bool => if p.2 then B p.1 else β * H.y p.1)
        (fun t : Φ × Ψ × Bool => if t.2.1 ∈ c.use t.1 then
          (if t.2.2 then H.Δ * a t.1 t.2.1 else H.y t.1 * aeval c.z (c.μ t.1 t.2.1)) else 0))) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Ext ι Φ Ψ → ℕ, e = Sum.elim (fun l => c.w l * i) (Sum.elim ![w094317, i, e0 - w094317, eT - w094317]
      (Sum.elim (fun p : Φ × Bool => if p.2 then eT - c.lam p.1 * i else e0 + (10 * k ^ 3 - c.E - c.lam p.1) * i)
        (fun t : Φ × Ψ × Bool => if t.2.2 then eT - c.lam t.1 * i + min (c.mu t.1 t.2.1) (k ^ 2) * i - w094317
          else (10 * k ^ 3 - c.E - c.lam t.1 + min (c.mu t.1 t.2.1) (k ^ 2)) * i))) := ⟨_, rfl⟩
  have w569478 : ∀ l, Y (.inl l) = c.z l := fun l => by rw [hY]; rfl
  have w938855 : Y (.inr (.inl 0)) = H.U := by rw [hY]; rfl
  have w910977 : Y (.inr (.inl 1)) = H.M := by rw [hY]; rfl
  have w951490 : Y (.inr (.inl 2)) = m' * H.Δ := by rw [hY]; rfl
  have w153128 : Y (.inr (.inl 3)) = w160042 := by rw [hY]; rfl
  have w280421 : ∀ f, Y (.inr (.inr (.inl (f, false)))) = β * H.y f := fun f => by rw [hY]; rfl
  have w617146 : ∀ f, Y (.inr (.inr (.inl (f, true)))) = B f := fun f => by rw [hY]; rfl
  have w292590 : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, false)))) =
      if ψ ∈ c.use f then H.y f * aeval c.z (c.μ f ψ) else 0 := fun f ψ => by rw [hY]; rfl
  have vA : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, true)))) = if ψ ∈ c.use f then H.Δ * a f ψ else 0 :=
    fun f ψ => by rw [hY]; rfl
  have w337609 : ∀ l, e (.inl l) = c.w l * i := fun l => by rw [he]; rfl
  have w144442 : e (.inr (.inl 0)) = w094317 := by rw [he]; rfl
  have w717726 : e (.inr (.inl 1)) = i := by rw [he]; rfl
  have em : e (.inr (.inl 2)) = e0 - w094317 := by rw [he]; rfl
  have w388186 : e (.inr (.inl 3)) = eT - w094317 := by rw [he]; rfl
  have w445233 : ∀ f, e (.inr (.inr (.inl (f, false)))) = e0 + (10 * k ^ 3 - c.E - c.lam f) * i := fun f => by
    rw [he]; rfl
  have eB : ∀ f, e (.inr (.inr (.inl (f, true)))) = eT - c.lam f * i := fun f => by rw [he]; rfl
  have w679729 : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) =
      (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i := fun f ψ => by rw [he]; rfl
  have eA : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, true)))) =
      eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - w094317 := fun f ψ => by rw [he]; rfl
  refine ⟨Y, e, fun l => ⟨w569478 l, w337609 l⟩, w938855, w910977, w717726, fun f ψ => ⟨w679729 f ψ, fun h => by rw [w292590, if_pos h]⟩, ?_, ?_⟩
  ·
    have w257143 : c.θ ≤ i * L + L := by linarith only [w264240]
    have w407492 : w094317 ≤ eT := by rw [w976941]; exact w915939.trans (Nat.le_add_right _ _)
    have w831488 : (1 : ℝ) / 2 ≤ L := by linarith only [hL2, w203211]
    have w589715 : 27 * L ≤ (k : ℝ) ^ 3 * L := mul_le_mul_of_nonneg_right w053404 hL.le
    have w017117 : 3 * ((k : ℝ) ^ 2 * L) ≤ (k : ℝ) ^ 3 * L := by
      have := mul_le_mul_of_nonneg_right w146636 hL.le; linarith
    have w028956 : 3 * ((k : ℝ) * L) ≤ (k : ℝ) ^ 2 * L := by
      have := mul_le_mul_of_nonneg_right hK2 hL.le; linarith
    have hKL : (k : ℝ) ≤ 2 * ((k : ℝ) * L) := by
      have := mul_le_mul_of_nonneg_left w831488 (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    have w282941 : 0 ≤ (i : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have w085079 : 0 ≤ (e0 : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have w866957 : (0 : ℝ) ≤ w094317 * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have w503267 : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have w073075 : (k : ℝ) ^ 3 * (i * L) ≤ (k : ℝ) ^ 3 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have w053075 : (k : ℝ) ^ 2 * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have w045678 : w168457 (0 : 𝓞 F) = 0 := by unfold w168457; simp [house]
    have w375789 : w780992 n (0 : 𝓞 F) := by simpa using w843004 0
    have w817497 : w168457 H.U ≤ e0 * L := by linarith only [hU, w392273, w588374, w965683, w634621]
    have w153682 : 0 ≤ (1 + (k : ℝ) ^ 2) * c.θ := mul_nonneg (by positivity) w965683
    have w369559 : (eT : ℝ) * L ≤ 71 * (k : ℝ) ^ 4 * c.θ := by
      have h1 : (c.E : ℝ) * (i * L) ≥ 0 := mul_nonneg (Nat.cast_nonneg _) w282941
      rw [w251178, he0]; linarith only [h1, w503267, w073075, hi1, w392273, w588374, w965683]
    intro l
    rcases l with l | j | ⟨f, _ | _⟩ | ⟨f, ψ, _ | _⟩
    · rw [w569478, w337609]
      obtain ⟨-, hwk, hzf, w147078⟩ := hw l
      have hwr : (c.w l : ℝ) ≤ k := by exact_mod_cast hwk
      have h1 : (c.w l : ℝ) * (i * L) ≤ k * c.θ := mul_le_mul hwr hi1 w282941 (by positivity)
      have h2 : (k : ℝ) * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right w905518 w965683
      have h3 : (c.w l : ℝ) * c.θ ≤ c.w l * (i * L) + c.w l * L := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left w257143 (by positivity)
      have h4 : (c.w l : ℝ) * L ≤ k * L := mul_le_mul_of_nonneg_right hwr hL.le
      refine ⟨hzf, ?_, ?_⟩ <;> rw [Nat.cast_mul]
      · linarith only [h1, h2, w588374, w965683]
      · linarith only [w147078, h3, h4, w028956, w017117, w589715, hL]
    · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      · rw [w938855, w144442]
        refine ⟨by rw [hU']; exact w843004 U', by linarith only [w526632, hU, w935669, hi1, w392273, w588374, w965683],
          by linarith only [w367630, w589715, hL]⟩
      · rw [w910977, w717726]
        refine ⟨by rw [hM']; exact w843004 M', by linarith only [hi1, w588374, w965683], by linarith only [hM, w257143, w589715, hL]⟩
      · rw [w951490, em]
        have hN : w168457 ((((q : ℤ) ^ e0 : ℤ) : 𝓞 F)) ≤ e0 * L := by
          have hc : (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) = (((q : ℤ) ^ e0 : ℤ) : F) := by simp
          have h1 : house (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) ≤ (q : ℝ) ^ e0 := by
            rw [hc, house_intCast]; push_cast; exact (abs_of_nonneg (by positivity)).le
          have h2 : (1 : ℝ) ≤ (q : ℝ) ^ e0 := one_le_pow₀ (by linarith)
          have := w357141 h2 h1
          rw [Real.log_pow, ← w842274] at this
          exact this
        have w326949 : w168457 β ≤ e0 * L := by linarith
        have w032132 : w168457 (m' * H.Δ * H.U) ≤ Real.log 2 + e0 * L := by
          have : m' * H.Δ * H.U = β - (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) := by rw [w499597]; ring
          rw [this]
          exact w255018 w085079 w326949 hN
        have hm := w915451 (x := m' * H.Δ) (Y := Real.log 2 + e0 * L      - w168457 H.U) H.place.1 w416294 (by linarith only [w817497, w203211]) (by rw [sub_add_cancel]; exact w032132)
        have w672386 : ((e0 - w094317 : ℕ) : ℝ) = e0 - w094317 := Nat.cast_sub w915939
        refine ⟨by rw [mul_comm]; exact w843004 m', ?_, ?_⟩ <;> rw [w672386]
        · linarith only [he0, w503267, w866957, w588374, w965683]
        · linarith only [hm, w526632, w317100, hL2, w589715, hL]
      · rw [w153128, w388186]
        obtain ⟨w713229, w767234⟩ := w671926
        have hsum : w160042 * H.U = ∑ f, (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) := by
          rw [Finset.sum_sub_distrib]
          have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
          rw [h2, w417285]; ring
        have w055743 : 0 ≤ e0 * L + (1 + (k : ℝ) ^ 2) * c.θ := add_nonneg w085079 (mul_nonneg (by positivity) w965683)
        have w220495 : ∀ f ∈ (Finset.univ : Finset Φ),
            w168457 (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) ≤
              Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ) := by
          intro f _
          have hl := (c.lead f).2.2
          have hlt : (c.lam f : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right (w199635 f) w965683
          refine w255018 w055743 ?_ ?_
          · have t1 := w830469.w137327 H.M (β * H.y f * aeval c.z (c.Λ f))
            have t2 := w830469.w137327 (β * H.y f) (aeval c.z (c.Λ f))
            have w823203 := w398775 f
            linarith only [t1, t2, w823203, hl, hlt, hM]
          · have t1 := w830469.w137327 (B f) (aeval c.z (c.Λ f))
            have t2 := (hB f).2.1
            linarith only [t1, t2, hl, hlt, w817497]
        have w619259 := w119883 Finset.univ _ (add_nonneg (Real.log_nonneg (by norm_num)) w055743) w220495
        rw [← hsum, Finset.card_univ] at w619259
        have w846386 : Real.log (Fintype.card Φ + 1) ≤ k := by
          have t := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Fintype.card Φ + 1)
          linarith only [t, w905033]
        have w987620 : 0 ≤ Real.log (Fintype.card Φ + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Φ)])
        have hA := w915451 (x := w160042) (Y := Real.log (Fintype.card Φ + 1) + (Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ)) - w168457 H.U)
          H.place.1 w416294 (by linarith only [w987620, w203211, w817497, w153682]) (by linarith only [w619259])
        have hP1 : (1 + (k : ℝ) ^ 2) * c.θ ≤ (1 + (k : ℝ) ^ 2) * (i * L) + (1 + (k : ℝ) ^ 2) * L := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left w257143 (by positivity)
        have hP2 : 0 ≤ (10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * (i * L) := mul_nonneg (by linarith) w282941
        have w251034 : ((eT - w094317 : ℕ) : ℝ) = eT - w094317 := Nat.cast_sub w407492
        refine ⟨by rw [w767234]; exact w843004 _, ?_, ?_⟩ <;> rw [w251034]
        · linarith only [w369559, w866957, w588374, w965683]
        · linarith only [hA, w251178, w526632, hP1, hP2, w846386, hKL, w317100, hL2, w028956, w017117, w589715, hL, w203211]
    ·
      rw [w280421, w445233]
      obtain ⟨y'', w417329⟩ := hy' f
      have hGf := hG f
      have w498175 : 0 ≤ ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) w282941
      have w690464 : ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) ≤ 10 * ((k : ℝ) ^ 3 * c.θ) := by
        have w952469 : 0 ≤ (c.E : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) w282941
        have hli : 0 ≤ (c.lam f : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) w282941
        rw [hGf]; linarith only [w073075, w952469, hli]
      refine ⟨by rw [w417329, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact w843004 _, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_mul]; linarith only [w690464, w503267, he0, w392273, w588374, w965683]
      · have w409617 := w398775 f; rw [Nat.cast_add, Nat.cast_mul]; linarith only [w409617, w498175, w589715, hL]
    ·
      rw [w617146, eB]
      obtain ⟨b', hb'⟩ := (hB f).1
      have w222776 := (hB f).2.1
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast w005126 f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have w911673 : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      refine ⟨by rw [hb']; exact w843004 _, ?_, ?_⟩
      · linarith only [h5, w369559, w588374, w965683]
      · linarith only [w222776, w911673, hU, w634621, w392273, w588374, w965683, w589715, hL]
    ·
      rw [w292590, w679729]
      have w159613 : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hcast : (((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i : ℕ) : ℝ) * L =
          (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) := by
        push_cast [Nat.cast_sub (w076789 f), Nat.sub_sub]; ring
      have w819175 : 0 ≤ 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) := by
        have t1 := w199635 f; have t2 : (0 : ℝ) ≤ (min (c.mu f ψ) (k ^ 2) : ℕ) := Nat.cast_nonneg _
        linarith only [t1, t2, w939143, hK2, w146636]
      have w821773 : 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) ≤ 10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 := by
        have t1 : (0 : ℝ) ≤ c.lam f := Nat.cast_nonneg _
        have t2 : (0 : ℝ) ≤ c.E := Nat.cast_nonneg _
        push_cast at w159613 ⊢; linarith only [t1, t2, w159613]
      have w974735 : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) ≤
          (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * c.θ :=
        mul_le_mul w821773 hi1 w282941 (by positivity)
      have w141460 := mul_nonneg w819175 w282941
      split_ifs with h
      · have hμ := c.term f ψ h
        have w952903 : c.mu f ψ ≤ k ^ 2 := hμ.1.2.2.2
        have w220495 := H.term f ψ h
        obtain ⟨y'', w417329⟩ := hy' f
        have w460291 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) = c.mu f ψ := by rw [min_eq_left w952903]
        rw [w460291] at hcast w819175 w821773 w974735 w141460
        have hP : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ ≤
            (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * (i * L) + (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * L := by
          have t1 := mul_le_mul_of_nonneg_left w257143 w819175
          have t2 := mul_le_mul_of_nonneg_right w821773 hL.le
          linarith only [t1, t2]
        refine ⟨by rw [w417329, mul_assoc]; exact w843004 _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [w974735, w392273, w896231, w588374, w965683]
        · linarith only [w220495, hP, w017117, w589715, hL]
      · refine ⟨w375789, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [w974735, w392273, w896231, w588374, w965683]
        · rw [w045678]; linarith only [w141460, w589715, hL]
    ·
      rw [vA, eA]
      have w159613 : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hle : w094317 ≤ eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i :=
        (w915939.trans (w005126 f)).trans (Nat.le_add_right _ _)
      have hcast : ((eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - w094317 : ℕ) : ℝ) * L =
          ((eT - c.lam f * i : ℕ) : ℝ) * L + (min (c.mu f ψ) (k ^ 2) : ℕ) * (i * L) - w094317 * L := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast w005126 f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h3 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := by
        push_cast at w159613 ⊢; exact mul_le_mul w159613 hi1 w282941 (by positivity)
      have h4 : 0 ≤ ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) w282941
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have w911673 : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      split_ifs with h
      · have hμ := c.term f ψ h
        have w952903 : (c.mu f ψ : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hμ.1.2.2.2
        have w522160 : H.Δ * a f ψ * H.U = B f * aeval c.z (c.μ f ψ) := by rw [ha f ψ h]; ring
        have hl : w168457 (H.Δ * a f ψ * H.U) ≤ (c.θ + c.mu f ψ * c.θ) + w168457 H.U := by
          rw [w522160]
          have t1 := w830469.w137327 (B f) (aeval c.z (c.μ f ψ))
          have t2 := (hB f).2.1
          have w823203 := hμ.2
          linarith only [t1, t2, w823203]
        have hmt : (c.mu f ψ : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right w952903 w965683
        have hA := w915451 H.place.1 w416294 (add_nonneg w965683 (mul_nonneg (Nat.cast_nonneg _) w965683)) hl
        refine ⟨w843004 _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, w866957, w369559, w392273, w896231, w588374, w965683]
        · linarith only [hA, w911673, h4, w526632, hU, w634621, hmt, w392273, w896231, w588374, w965683, w317100, hL2, w589715, hL]
      · refine ⟨w375789, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, w866957, w369559, w392273, w896231, w588374, w965683]
        · rw [w045678]; linarith only [w911673, h4, w526632, hU, w634621, w392273, w588374, w965683, w589715, hL]
  ·
    have w190203 : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have w044465 : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, w569478, w337609]
    have hΛ : ∀ f, aeval (fun l => (c.z l : F) / (q : F) ^ (c.w l * i)) (c.Λ f) =
        ((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i) :=
      fun f => w137723 _ _ _ _ _ (c.lead f).1.2.2.1
    have w407492 : w094317 ≤ eT := by rw [w976941]; exact w915939.trans (Nat.le_add_right _ _)
    intro j
    rcases j with j | _ | ⟨f, ψ, _ | _⟩
    · obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
      simp only [w782342]
      rw [aeval_rename, w044465, w137723 c.w c.z (q : F) i D hD.2.2.1, hz]
      simp
    · simp only [w782342, map_sub, map_mul, map_sum, aeval_X, aeval_rename, w044465, hΛ]
      simp only [w910977, w717726, w280421, w445233, w153128, w388186, w938855, w144442, w617146, eB]
      have hx : ∀ f, i + (e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.lam f * i) = eT := fun f => by
        have h1 : 10 * k ^ 3 - c.E - c.lam f + 1 + c.lam f = 10 * k ^ 3 - c.E + 1 := by have := w076789 f; omega
        rw [w976941, ← h1]; ring
      have t1 : ∀ f, (H.M : F) / (q : F) ^ i * (((β * H.y f : 𝓞 F) : F) / (q : F) ^ (e0 + (10 * k ^ 3 - c.E - c.lam f) * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i))) =
          ((H.M * (β * H.y f * aeval c.z (c.Λ f)) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [w787826 _ _ rfl, w787826 _ _ (hx f)]; push_cast; ring
      have t2 : ∀ f, ((B f : 𝓞 F) : F) / (q : F) ^ (eT - c.lam f * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i)) =
          ((B f * aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [w787826 _ _ (Nat.sub_add_cancel (w438896 f))]; push_cast; ring
      have w823203 : (w160042 : F) / (q : F) ^ (eT - w094317) * ((H.U : F) / (q : F) ^ w094317) = ((w160042 * H.U : 𝓞 F) : F) / (q : F) ^ eT := by
        rw [w787826 _ _ (Nat.sub_add_cancel w407492)]; push_cast; ring
      rw [Finset.mul_sum]
      simp only [t1, t2, w823203]
      rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      have key : (∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f))) - w160042 * H.U - ∑ f, B f * aeval c.z (c.Λ f) = 0 := by
        have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
        rw [h2, w417285]; ring
      have := congrArg ((↑) : 𝓞 F → F) key
      push_cast at this ⊢
      exact this
    · by_cases h : ψ ∈ c.use f
      · simp only [w782342, if_pos h]
        have hμ := (c.term f ψ h).1
        have w952903 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, map_add, map_one, aeval_X, aeval_rename, w044465,
          w137723 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [w951490, em, w938855, w144442, w292590, w679729, w280421, w445233, if_pos h, min_eq_left w952903]
        have w315501 : e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
            e0 + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := by ring
        rw [w787826 _ _ (Nat.sub_add_cancel w915939), w787826 _ _ w315501, pow_add]
        rw [w499597]
        field_simp
        push_cast
        ring
      · simp only [w782342, if_neg h, map_zero]
    · by_cases h : ψ ∈ c.use f
      · simp only [w782342, if_pos h]
        have hμ := (c.term f ψ h).1
        have w952903 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, w044465, w137723 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [w617146, eB, vA, eA, if_pos h, w938855, w144442, min_eq_left w952903]
        have hle : w094317 ≤ eT - c.lam f * i + c.mu f ψ * i := (w915939.trans (w005126 f)).trans (Nat.le_add_right _ _)
        rw [w787826 _ _ rfl, w787826 _ _ (Nat.sub_add_cancel hle), ← sub_div,
          div_eq_zero_iff]
        left
        have := congrArg ((↑) : 𝓞 F → F) (ha f ψ h)
        push_cast at this ⊢
        rw [this]; ring
      · simp only [w782342, if_neg h, map_zero]

end w439130.Flat
