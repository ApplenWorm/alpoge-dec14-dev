module
public import P.M43882

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355.w739761
open w439130.w966260.Core NumberField IsDedekindDomain

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def v732368 (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (w : w682678 L) (q : ℕ) (H : Fin s → v719381 d) : Prop :=
  Over w q ∧ v882934 ζ x g H ≠ 0 ∧ (∀ a, (H a).w225876) ∧ (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
    (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, w081247 w γ ∧ w140551 ζ x γ π ∧ ∀ a, (H a).perm = π)

def w188615 (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) :=
  σ.trans ((AlgEquiv.arrowCongr AlgEquiv.refl γ).trans σ.symm)

theorem w963470 (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    σ (w188615 σ γ i) y = γ (σ i y) := by
  simp [w188615]

theorem w150827 (ζ : L) (x : Fin d → L) (w : w682678 L) (H : Fin s → v719381 d) : w401505 ζ x w H ≤ 1 := by
  unfold w401505
  split_ifs <;> norm_num

theorem w628912 {ζ : L} {x : Fin d → L} {g : Fin d → Fin s → L} {H : Fin s → v719381 d}
    (h : v882934 ζ x g H ≠ 0) (a : Fin s) : (H a).v929462 ζ x ≠ 0 := fun h0 =>
  h (Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h0])

theorem w832149 {q : ℕ} (hq : q.Prime) (d : ℕ) :
    (padicValNat q d.factorial : ℝ) * Real.log q ≤ d := by
  haveI := Fact.mk hq
  have h1 : (q - 1) * padicValNat q d.factorial ≤ d := by
    rw [sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  have h2 : ((q : ℝ) - 1) * padicValNat q d.factorial ≤ d := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    rwa [Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one] at this
  have h3 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos)
  nlinarith [Nat.cast_nonneg (α := ℝ) (padicValNat q d.factorial)]

theorem w157998 [IsGalois ℚ L] (hT : w520028) (hF : w738162.w864755) (hI : w173050) (hL : w736334)
    (hC : w079235) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hd : d ≤ Nat.card (L ≃ₐ[ℚ] L)) (hG : w597018 ζ (fun i => σ i x₀) g) (hΔ : (Matrix.of fun a => g (A a)).det ≠ 0)
    {w : w682678 L} {q : ℕ} (hw : Over w q) {P : Fin d → w682678 F} (hP : ∀ i, v354363 (σ i) w (P i)) :
    ∃ H, v732368 ζ (fun i => σ i x₀) g w q H ∧
      (∑ a, (w173320 (w628036 w q) (σ (A a) x₀) - w353121 (P (A a)) q x₀) - w628036 w q (Matrix.of fun a => g (A a)).det) *
          Real.log q - (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then 2 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) : ℝ) else 0) ≤
        (-w628036 w q (v882934 ζ (fun i => σ i x₀) g H) - w401505 ζ (fun i => σ i x₀) w H) * Real.log q := by
  have w463900 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  split_ifs with hq
  · obtain ⟨w085426, c, hc, hab⟩ := w790669 hw
    obtain ⟨H, hH, w513829, hle⟩ := hC L ζ (fun i => σ i x₀) g A w085426 hG.ne hΔ
    refine ⟨H, ⟨hw, w513829, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd hq h.not_ge⟩, ?_⟩
    have hc0 : 0 < c := (Real.log_pos one_lt_two).trans_le hc
    have w351557 : ∀ y, w173320 (fun y => -Real.log (w085426 y)) y = c * w173320 (w628036 w q) y := fun y => by
      rw [w101967, w101967, hab, hab, mul_add, mul_max_of_nonneg _ _ hc0.le, mul_zero]
    have hN := hab (d.factorial : ℕ)
    rw [w371108 hw d.factorial_ne_zero] at hN
    have hJ' := hab (v882934 ζ (fun i => σ i x₀) g H)
    simp only [w351557, ← Finset.mul_sum] at hle
    rw [hab] at hle
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have key : ∑ a, w173320 (w628036 w q) (σ (A a) x₀) - s * (1 + padicValNat q d.factorial) ≤
        w628036 w q (Matrix.of fun a => g (A a)).det - w628036 w q (v882934 ζ (fun i => σ i x₀) g H) := by
      refine le_of_mul_le_mul_left ?_ hc0
      have e1 : Real.log (w085426 (d.factorial : ℕ)) = -(c * padicValNat q d.factorial) := by linarith
      rw [e1] at hle
      nlinarith [mul_le_mul_of_nonneg_left hc hs]
    have w128125 : 0 ≤ ∑ a, w353121 (P (A a)) q x₀ := Finset.sum_nonneg fun a _ => w332190 ((hP _).over hw) x₀
    have h1 := w832149 hw.1 d
    have h2 : Real.log q ≤ Nat.card (L ≃ₐ[ℚ] L) :=
      (Real.log_le_self (Nat.cast_nonneg q)).trans (by exact_mod_cast hq)
    have h3 : (d : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd
    rw [Finset.sum_sub_distrib]
    nlinarith [mul_le_mul_of_nonneg_right key w463900, mul_nonneg w128125 w463900,
      mul_le_mul_of_nonneg_right (w150827 ζ (fun i => σ i x₀) w H) w463900,
      mul_le_mul_of_nonneg_left (h1.trans h3) hs, mul_le_mul_of_nonneg_left h2 hs]
  · have hq' := not_le.1 hq
    obtain ⟨γ, hγ⟩ := hT L w q hw hq'
    have w877104 : d < q := hd.trans_lt hq'
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hw.1).2 fun h => w877104.not_ge ((Nat.Prime.dvd_factorial hw.1).1 h)
    have hA : w140551 ζ (fun i => σ i x₀) γ (w188615 σ γ) :=
      ⟨w337738 hw hcop d.factorial_ne_zero hG.prim.pow_eq_one hγ.1, fun i => (w963470 σ γ i x₀).symm⟩
    have hpos : ∀ i, 0 < v121985 (P i) (q : F) := fun i => w820033 ((hP i).over hw)
    obtain ⟨H, hH, w513829, hle⟩ := hL hF L ζ (fun i => σ i x₀) g A w q γ (w188615 σ γ)
      (fun i => (v121985 (P i) (q : F)).toNat) hG hw w877104 hγ hA
      (fun i => ⟨by have := hpos i; omega, hI L F (σ i) w (P i) q γ hw hγ (hP i).v120212 x₀⟩) hΔ
    refine ⟨H, ⟨hw, w513829, fun a => (hH a).2, fun h => absurd h hq, fun _ => ⟨γ, _, hγ, hA, fun a => (hH a).1⟩⟩, ?_⟩
    rw [sub_zero]
    refine mul_le_mul_of_nonneg_right ?_ w463900
    have w128125 : ∀ i, w353121 (P i) q x₀ =
        if w.valuation L (σ i x₀) = 1 ∧ w.valuation L (1 - σ i x₀) = 1 then
          1 - 1 / (((v121985 (P i) (q : F)).toNat : ℕ) : ℝ) else 1 := fun i => by
      have e1 : (((v121985 (P i) (q : F)).toNat : ℕ) : ℝ) = v121985 (P i) (q : F) := by
        exact_mod_cast Int.toNat_of_nonneg (hpos i).le
      rw [w353121, e1]
      refine if_congr ?_ rfl rfl
      rw [(hP i).v756896, (hP i).v756896, map_sub, map_one, Valuation.map_sub_swap]
    simp only [w128125]
    linarith

theorem w324728 {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) :
    ∃ a, ∑ b, f b ≤ Nat.card G * f a := by
  obtain ⟨a, ha⟩ := Finite.exists_max f
  refine ⟨a, (Finset.sum_le_card_nsmul _ _ _ fun b _ => ha b).trans_eq ?_⟩
  simp

theorem w750773 (w : Nat.Primes → w682678 L) (τ : L →+* ℂ) {φ : ℝ → ℝ} (hφ : φ 0 = 0) {y : L}
    {S : Finset Nat.Primes} (hS : ∀ q ∉ S, ∀ γ : L ≃ₐ[ℚ] L, (w q).valuation L (γ y) = 1) :
    Nat.card (L ≃ₐ[ℚ] L) * w039379 w τ φ y =
      ∑ q ∈ S, ∑ γ : L ≃ₐ[ℚ] L, φ (w628036 (w q) q (γ y)) * Real.log q + ∑ γ : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (γ y)‖) := by
  have hn : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [w039379, mul_div_cancel₀ _ hn]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := S)]
  intro q hq
  by_contra h
  exact hq (Finset.sum_eq_zero fun γ _ => by rw [w862373 (hS q h γ), hφ, zero_mul])

theorem w975885 (x : F) : w351061.ht x ≤ w351061.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le (-(1 - x)) (1 : F)
  rw [Height.logHeight₁_one, Height.logHeight₁_neg, totalWeight_eq_finrank, neg_sub, sub_add_cancel] at h
  rw [w351061.ht, w351061.ht, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem w403151 (S : Finset Nat.Primes) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ q ∈ S, (if (q : ℕ) ≤ n then c else 0) ≤ (n + 1) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ n) (t := Finset.range (n + 1))
    (fun q : Nat.Primes => (q : ℕ)) (fun q hq => by simpa [Nat.lt_succ_iff] using (Finset.mem_filter.1 hq).2)
    (fun a _ b _ h => Subtype.ext h)
  rw [Finset.card_range] at this
  exact_mod_cast this

theorem w186158 {ι : Type} [Finite ι] (y : ι → L) :
    ∃ S : Finset Nat.Primes, ∀ q ∉ S, ∀ w : w682678 L, Over w q → ∀ i, y i ≠ 0 → w.valuation L (y i) = 1 := by
  have h := Set.finite_iUnion fun i : {i // y i ≠ 0} => w832450 i.2
  refine ⟨h.toFinset, fun q hq w hw i hi => ?_⟩
  by_contra h1
  exact hq (h.mem_toFinset.2 (Set.mem_iUnion.2 ⟨⟨i, hi⟩, w, hw, h1⟩))

end w439130.w966260.w930355.w739761

open w439130.w966260.Core w439130.w966260.w930355.w739761 NumberField in
theorem w439130.w966260.w930355.w754354 : w439130.w966260.w930355.w685062 := by
  intro hT hF hI hL hC w598609 w395855 w757326 w646797 L F _ _ _ _ _ d s σ x₀ ζ g A hd hG hΔ
  classical
  have w372449 : 0 < d := hd ▸ Module.finrank_pos
  have hdn : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ v389275 (σ ⟨0, w372449⟩)
  have hx0 : x₀ ≠ 0 := fun h => (hG.ne ⟨0, w372449⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hG.ne ⟨0, w372449⟩).2 (by simp [h])
  have w132172 : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  set Δ := (Matrix.of fun a => g (A a)).det with w963605
  choose w₀ hw₀ using fun q : Nat.Primes => w141057 (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose w hw using fun (q : Nat.Primes) (γ : L ≃ₐ[ℚ] L) => w063477 (γ : L →ₐ[ℚ] L) (w₀ q)
  choose P hP using fun (q : Nat.Primes) (γ : L ≃ₐ[ℚ] L) (i : Fin d) => w063477 (σ i) (w q γ)
  choose H hH hfin using fun (q : Nat.Primes) (γ : L ≃ₐ[ℚ] L) =>
    w157998 hT hF hI hL hC σ x₀ ζ g A hdn hG hΔ ((hw q γ).over (hw₀ q)) (hP q γ)
  choose w573637 w916062 hJi hinf using fun γ : L ≃ₐ[ℚ] L =>
    hC L ζ (fun i => σ i x₀) g A (place (τ₀.comp (γ : L →+* L))) hG.ne hΔ
  choose γ hγ using fun q : Nat.Primes => w324728 fun γ : L ≃ₐ[ℚ] L =>
    (-w628036 (w q γ) q (v882934 ζ (fun i => σ i x₀) g (H q γ)) - w401505 ζ (fun i => σ i x₀) (w q γ) (H q γ)) *
      Real.log (q : ℕ)
  obtain ⟨γi, w183926⟩ := w324728 fun γ : L ≃ₐ[ℚ] L =>
    Real.log ‖τ₀ (γ (v882934 ζ (fun i => σ i x₀) g (w573637 γ)))‖
  refine ⟨fun q => w q (γ q), fun q => H q (γ q), τ₀.comp (γi : L →+* L), w573637 γi, fun q => hH q (γ q), hJi γi,
    w916062 γi, ?_⟩
  obtain ⟨S, hS⟩ := w186158 (ι := (Unit ⊕ Fin d ⊕ Fin d) ⊕ (Fin s → v719381 d) ⊕ v719381 d)
    (Sum.elim (Sum.elim (fun _ => Δ) (Sum.elim (fun i => σ i x₀) fun i => σ i (1 - x₀)))
      (Sum.elim (v882934 ζ (fun i => σ i x₀) g) fun b => b.v929462 ζ fun i => σ i x₀))
  have hS' := fun q hq γ i hi => ((hw q γ).v756896 _).1 (hS q hq _ ((hw q γ).over (hw₀ q)) i hi)
  set n : ℝ := (Nat.card (L ≃ₐ[ℚ] L) : ℝ) with hn
  have w143865 : 0 < n := Nat.cast_pos.2 Nat.card_pos
  have hcard : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = n := by rw [hn, Nat.card_eq_fintype_card]
  have w534402 := w750773 w₀ τ₀ (φ := id) rfl fun q hq γ => hS' q hq γ (.inl (.inl ())) hΔ
  have ex := fun i => w750773 w₀ τ₀ (φ := id) rfl fun q hq γ =>
    hS' q hq γ (.inl (.inr (.inl i))) (hG.ne i).1
  have w766643 := fun i => w750773 w₀ τ₀ (φ := fun v => max v 0) (max_self 0) fun q hq γ =>
    hS' q hq γ (.inl (.inr (.inr i))) ((map_ne_zero (σ i)).2 w132172)
  simp only [Sum.elim_inl, Sum.elim_inr, id, ← hn] at w534402 ex w766643
  rw [w598609 L w₀ τ₀ _ hw₀ hΔ] at w534402
  have coord : ∀ i, n * (w351061.ht x₀ - Real.log 2 - w351061.w647290 x₀ - Real.log |(discr F : ℝ)| / d) ≤
      ∑ q ∈ S, ∑ γ : L ≃ₐ[ℚ] L, (w173320 (w628036 (w q γ) q) (σ i x₀) - w353121 (P q γ i) q x₀) * Real.log (q : ℕ) +
        ∑ γ : L ≃ₐ[ℚ] L, w173320 (fun y => -Real.log ‖τ₀ (γ y)‖) (σ i x₀) := fun i => by
    have h1 := ex i
    rw [w598609 L w₀ τ₀ _ hw₀ (hG.ne i).1] at h1
    have h2 := mul_le_mul_of_nonneg_left (w757326 w395855 L F (σ i) w₀ τ₀ _ hw₀ w132172) w143865.le
    rw [w766643 i] at h2
    have h3 := w646797 w395855 L F (σ i) w₀ x₀ (fun q γ => P q γ i) S hw₀ hx0 hx1 fun q γ y =>
      ((hP q γ i).v120212 y).trans ((hw q γ).v120212 _)
    rw [div_le_iff₀ w143865, hd] at h3
    have h4 : ∑ q ∈ S, ∑ γ : L ≃ₐ[ℚ] L, w353121 (P q γ i) q x₀ * Real.log (q : ℕ) ≤
        (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d) * n := by
      simp only [finsum_eq_sum_of_fintype] at h3
      convert h3 using 4
      rw [w353121]
    have h5 := mul_le_mul_of_nonneg_left (w975885 x₀) w143865.le
    have e1 : 1 - σ i x₀ = σ i (1 - x₀) := by rw [map_sub, map_one]
    simp only [w101967, e1, (hw _ _).w214626, AlgEquiv.coe_algHom, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    linarith
  have hsupp : ∑ᶠ q : Nat.Primes, (-w628036 (w q (γ q)) q (v882934 ζ (fun i => σ i x₀) g (H q (γ q))) -
      w401505 ζ (fun i => σ i x₀) (w q (γ q)) (H q (γ q))) * Real.log (q : ℕ) = ∑ q ∈ S, _ :=
    finsum_eq_sum_of_support_subset _ fun q hq => by
      by_contra h
      have hu := hS q h _ (hH q (γ q)).1
      refine hq ?_
      have e1 := w862373 (q := q) (hu (.inr (.inl (H q (γ q)))) (hH q (γ q)).2.1)
      have e2 : w401505 ζ (fun i => σ i x₀) (w q (γ q)) (H q (γ q)) = 0 :=
        if_pos fun a => hu (.inr (.inr (H q (γ q) a))) (w628912 (hH q (γ q)).2.1 a)
      simp only [Sum.elim_inl, Sum.elim_inr] at e1
      simp only [e1, e2, neg_zero, sub_zero, zero_mul]
  rw [hsupp]
  refine le_of_mul_le_mul_left ?_ w143865
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have w203211 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have a1 := Finset.sum_le_sum fun q (_ : q ∈ S) => (Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ) => hfin q γ).trans (hγ q)
  have a2 : ∑ γ : L ≃ₐ[ℚ] L, (∑ a, w173320 (fun y => -Real.log ‖τ₀ (γ y)‖) (σ (A a) x₀) - s -
      -Real.log ‖τ₀ (γ Δ)‖) ≤ n * Real.log ‖τ₀ (γi (v882934 ζ (fun i => σ i x₀) g (w573637 γi)))‖ := by
    refine (Finset.sum_le_sum fun γ _ => ?_).trans w183926
    have h := hinf γ
    simp only [place_apply, RingHom.comp_apply, RingHom.coe_coe, map_natCast, Complex.norm_natCast] at h
    nlinarith [mul_nonneg hs (Real.log_natCast_nonneg d.factorial), mul_le_mul_of_nonneg_left w203211 hs]
  have a3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => coord (A a)
  have w560602 := w403151 S (Nat.card (L ≃ₐ[ℚ] L)) (c := 2 * (s + 1) * n) (by positivity)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at a3
  have e1 : ∀ q : Nat.Primes, ∑ γ : L ≃ₐ[ℚ] L,
      ((∑ a, (w173320 (w628036 (w q γ) q) (σ (A a) x₀) - w353121 (P q γ (A a)) q x₀) - w628036 (w q γ) q Δ) * Real.log (q : ℕ) -
        if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then 2 * (s + 1) * n else 0) =
      ∑ a, ∑ γ : L ≃ₐ[ℚ] L, (w173320 (w628036 (w q γ) q) (σ (A a) x₀) - w353121 (P q γ (A a)) q x₀) * Real.log (q : ℕ) -
        ∑ γ : L ≃ₐ[ℚ] L, w628036 (w₀ q) q (γ Δ) * Real.log (q : ℕ) -
        n * if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then 2 * (s + 1) * n else 0 := fun q => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Finset.sum_comm,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [sub_mul, Finset.sum_mul, (hw q γ).w214626 q Δ]
    rfl
  rw [Finset.sum_congr rfl fun q _ => e1 q, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at a1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at a2
  have w531508 := mul_le_mul_of_nonneg_left w560602 w143865.le
  have w142267 : n * (s * Real.log 2) ≤ n * s := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs w203211) w143865.le
  have a7 : n * (2 * s + (n + 1) * (2 * (s + 1) * n)) ≤ n * (4 * (s + 1) * (n + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hs w143865.le, mul_nonneg hs (sq_nonneg n), sq_nonneg n]) w143865.le
  change _ ≤ n * (_ + Real.log ‖τ₀ (γi (v882934 ζ (fun i => σ i x₀) g (w573637 γi)))‖)
  rw [← hn] at w531508
  linarith
