module
public import P.M94020

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w836271
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217 w439130.V.v801307
open w439130.v896959 (w168457 w627752)
open w439130.V (w021680)

namespace w236897

theorem w991597 : v023688 0 = 0 := by
  simp [v023688]

theorem w640513 {x : ℤ} (hx : x ≠ 0) : v023688 x = Real.log |(x : ℝ)| := by
  unfold v023688
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hx

theorem w676886 {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : v023688 (x * y) = v023688 x + v023688 y := by
  rw [w640513 (mul_ne_zero hx hy), w640513 hx, w640513 hy, Int.cast_mul, abs_mul,
    Real.log_mul (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hx)) (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hy))]

theorem w956097 {x : ℤ} (hx : x ≠ 0) (m : ℕ) : v023688 (x ^ m) = m * v023688 x := by
  rw [w640513 (pow_ne_zero m hx), w640513 hx, Int.cast_pow, abs_pow, Real.log_pow]

theorem w154764 {w : ℕ} (hw : 0 < w) : v023688 (w : ℤ) = Real.log w := by
  rw [w640513 (by exact_mod_cast hw.ne'), Int.cast_natCast, Nat.abs_cast]

theorem v938391 (F : Type) [Field F] [NumberField F] (w : ℕ) :
    Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
  have h := Algebra.norm_algebraMap (S := 𝓞 F) (w : ℤ)
  rw [RingOfIntegers.rank] at h
  simpa using h

theorem w279225 (σ : Type) [Fintype σ] (κ : ℕ) : ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ)
    (mon : μ → σ →₀ ℕ), Function.Injective mon ∧ (∀ b, Finsupp.degree (mon b) = κ) ∧
      ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon := by
  classical
  have hmem : ∀ b : σ →₀ ℕ, b ∈ (Finset.univ.finsuppAntidiag κ : Finset (σ →₀ ℕ)) ↔ Finsupp.degree b = κ := by
    intro b
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  exact ⟨_, inferInstance, inferInstance, Subtype.val, Subtype.val_injective, fun b => (hmem _).1 b.2,
    fun b hb => ⟨⟨b, (hmem b).2 hb⟩, rfl⟩⟩

theorem w173943 (A B D q : ℝ) (hq : 0 < q) : ∃ G : ℕ → ℕ, ∀ j : ℕ,
    A + (j + 1) * B + (∑ i ∈ Finset.range j, (G i : ℝ)) * D + 1 ≤ G j * q := by
  let g : ℕ → ℕ → ℕ := fun j S => ⌈(A + (j + 1) * B + (S : ℝ) * D + 1) / q⌉₊
  let S : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + g i s) j
  have hS : ∀ j, (∑ i ∈ Finset.range j, ((g i (S i) : ℕ) : ℝ)) = ((S j : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero => simp [S]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      show ((S j : ℕ) : ℝ) + ((g j (S j) : ℕ) : ℝ) = ((S j + g j (S j) : ℕ) : ℝ)
      push_cast
      ring
  refine ⟨fun j => g j (S j), fun j => ?_⟩
  rw [hS]
  have h := Nat.le_ceil ((A + (j + 1) * B + (S j : ℝ) * D + 1) / q)
  rwa [div_le_iff₀ hq] at h

theorem w670050 {a d E K : ℕ} (hK : 2 ≤ K) {γ' J w937499 w164232 H C D : ℝ} (w513829 : 0 < J)
    (hu : (d * γ' + 1) * J ≤ a * w937499) (hx : d * H ≤ w164232 + C * D) (hD : E * C * D ≤ J / 2) :
    d * (γ' + E * (H / J)) + 1 / K ≤ (a * w937499 + E * w164232) / J := by
  rw [le_div_iff₀ w513829]
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have w439717 : 1 / (K : ℝ) * J ≤ J / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have e : (d * (γ' + E * (H / J)) + 1 / K) * J = d * γ' * J + E * (d * H) + 1 / (K : ℝ) * J := by
    field_simp
  rw [e]
  have hE := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) E)
  nlinarith

theorem w192893 {c₀ a' d K : ℕ} (hK : 1 ≤ K) {G : ℕ → ℕ} {t r T W : ℝ} (hr : 0 < r) (w970608 : W ≤ T)
    (hG : ∀ j : ℕ, c₀ * t + (j + 1) * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) + 1 ≤ G j * (r / 4))
    (j : ℕ) : c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * (W - r / 4) + G i * (d - 1) * W) + 1 / K ≤
      G j * (d * W) := by
  have w220495 : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W =
      a' * (W - r / 4) + G i * (d * W) - G i * (r / 4) := fun i => by ring
  have ha' : (a' : ℝ) * (W - r / 4) ≤ a' * T := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have w488771 : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W ≤ a' * T + G i * (d * T) := by
    intro i
    rw [w220495]
    have h1 : (G i : ℝ) * (d * W) ≤ G i * (d * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w970608 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (G i : ℝ) * (r / 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  have hsum : ∑ i ∈ Finset.range j, (((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W) ≤
      j * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) := by
    calc _ ≤ ∑ i ∈ Finset.range j, ((a' : ℝ) * T + G i * (d * T)) := Finset.sum_le_sum fun i _ => w488771 i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_mul]
  have hK1 : (1 : ℝ) / K ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hK
  rw [Finset.sum_range_succ, w220495]
  have := hG j
  nlinarith

end w236897

open w236897 in
theorem w098842 : w187337 := by
  intro w727006 wide w039296 bound point form w951560 hcoeff w127820 γ α β σ _ _ _ _ den num e u n k d a a' κ E hn
    r hr
  obtain ⟨μ, _, _, mon, w186609, w408761, w084302⟩ := w279225 σ κ
  obtain ⟨N, w936500, -⟩ := bound γ α den
  obtain ⟨c₀, hc₀⟩ := w039296 d N n k a a' κ E hn
  obtain ⟨C, w819175, w290885⟩ := point γ α β σ den num e u k d a E μ mon r hr
  have w846707 : 0 ≤ C + k := by positivity
  obtain ⟨G, hG⟩ := w173943 (c₀ * (C + k)) (a' * (r + C)) (d * (r + C)) (r / 4) (by linarith)
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  obtain ⟨K, w391713, w284538, hK2, hKC, w188067, hKG⟩ : ∃ K : ℕ, k₀ ≤ K ∧ k ≤ K ∧ 2 ≤ K ∧ C ≤ K ∧ (k : ℝ) + d * C ≤ K ∧
      ∀ j < d, G j ≤ K := by
    refine ⟨max k₀ (max k (max 2 (max ⌈C⌉₊ (max ⌈(k : ℝ) + d * C⌉₊ (∑ i ∈ Finset.range d, G i))))),
      by simp, by simp, by simp, (Nat.le_ceil C).trans (by exact_mod_cast (by simp)),
      (Nat.le_ceil _).trans (by exact_mod_cast (by simp)), fun j hj => ?_⟩
    have : G j ≤ ∑ i ∈ Finset.range d, G i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    exact this.trans (by simp)
  obtain ⟨w755656, w770969, w193087⟩ := wide d (v409706 α β μ) (β ⊕ Bool ⊕ μ × μ) n (d + 1) K hn (by omega)
  have w821773 : 0 < C + 1 := by linarith
  have w355375 : 0 < 2 * (E : ℝ) * C + 2 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) E) w819175
    nlinarith
  obtain ⟨ρ, w401770, w653026, w158576, hρr, w499485⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (C + 1) * ρ ≤ w755656 ∧ 4 * (C + 1) * ρ ≤ r ∧
      (2 * E * C + 2) * ρ ≤ 1 := by
    refine ⟨min 1 (min (w755656 / (C + 1)) (min (r / (4 * (C + 1))) (1 / (2 * E * C + 2)))), ?_, min_le_left _ _, ?_,
      ?_, ?_⟩
    · exact lt_min one_pos (lt_min (div_pos w770969 w821773) (lt_min (div_pos hr (by linarith)) (div_pos one_pos w355375)))
    · rw [mul_comm, ← le_div_iff₀ w821773]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [mul_comm, ← le_div_iff₀ (by linarith)]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [mul_comm, ← le_div_iff₀ w355375]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, w401770, ?_⟩
  intro F _ _ hd J γ' c z τ M hIP hγ' hzu w225853
  by_contra w365541
  obtain ⟨w970660, w947525⟩ := w727006 F
  have w036293 : w627752 F ≤ ρ * J := hIP.discr
  have w513829 : 0 < J := by
    by_contra h
    push Not at h
    nlinarith
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have w045678 : ∀ y : 𝓞 F, 0 ≤ w168457 y := fun y => (w947525 y 0).2.2.2.1
  have w144644 : C * w627752 F ≤ r * J / 4 := by
    have h4 : C * ρ ≤ r / 4 := by nlinarith
    calc C * w627752 F ≤ C * (ρ * J) := mul_le_mul_of_nonneg_left w036293 w819175
      _ = (C * ρ) * J := by ring
      _ ≤ r / 4 * J := mul_le_mul_of_nonneg_right h4 w513829.le
      _ = r * J / 4 := by ring
  have w346195 : E * C * w627752 F ≤ J / 2 := by
    have w076856 : 0 ≤ (E : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) w819175
    have h2 : (E : ℝ) * C * ρ ≤ 1 / 2 := by nlinarith
    calc (E : ℝ) * C * w627752 F ≤ E * C * (ρ * J) := mul_le_mul_of_nonneg_left w036293 w076856
      _ = (E * C * ρ) * J := by ring
      _ ≤ 1 / 2 * J := mul_le_mul_of_nonneg_right h2 w513829.le
      _ = J / 2 := by ring
  have w917346 : ∀ b : μ → 𝓞 F, (∀ i, w168457 (b i) ≤ r * J) →
      ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0 := by
    intro b hb hsum
    by_contra w055743
    exact w365541 (form σ μ κ mon w186609 w408761 F (fun j => z (.inl (e j))) (r * J) b (mul_pos hr w513829).le hb w055743 hsum)
  obtain ⟨x, w, hxz, hrel, hx1, hx2, hx3, hw, hx0, w557112, hxC, w595197, hm, w128405, hP, w795580⟩ :=
    w290885 F hd ρ J c z τ M w401770 w653026 hIP w917346
  have hden : w021680 c (z ∘ .inl) den ≠ 0 := hIP.w330723
  have w400817 : x (.inr (.inl 1)) ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero hx0 hden
  have w232460 : x (.inr (.inl 3)) ≠ 0 := by
    rw [hx3]
    exact Nat.cast_ne_zero.mpr hw.ne'
  set P := x (.inr (.inl 1)) * w021680 c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det with w799076
  have w003307 : Algebra.norm ℤ P ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero w400817 hden) w232460) w557112)
  have w646646 := hIP.modulus.1
  have w206482 : M * Algebra.norm ℤ P ≠ 0 := mul_ne_zero w646646 w003307
  have w951294 : v023688 (M * Algebra.norm ℤ P) ≤ K * J := by
    rw [w676886 w646646 w003307]
    have h1 := hIP.modulus.2
    have h2 : v023688 (Algebra.norm ℤ P) ≤ d * w168457 P := by
      rw [← hd]
      exact (w947525 P 0).2.2.2.2.2.2.1
    have h3 := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) d)
    have h4 := mul_le_mul_of_nonneg_right w188067 w513829.le
    nlinarith
  have w447533 : Algebra.norm ℤ (w021680 c (z ∘ .inl) den) ∣ M * Algebra.norm ℤ P := by
    refine Dvd.dvd.mul_left ?_ M
    rw [w799076, map_mul, map_mul, map_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  obtain ⟨τ', w458371, w554596⟩ : ∃ τ' : v409706 α β μ → ℝ, (∀ l, τ' (.inl l) = τ l) ∧
      ∀ l, τ' (.inr l) = w168457 (x (.inr l)) / J :=
    ⟨Sum.elim τ fun l => w168457 (x (.inr l)) / J, fun _ => rfl, fun _ => rfl⟩
  have w491646 : τ' ∘ Sum.inl = τ := funext w458371
  have hsize : ∀ l, w168457 (x l) ≤ τ' l * J ∧ τ' l ≤ K ∧ 0 ≤ τ' l ∧ τ' l ≤ C + k := by
    rintro (l | l)
    · rw [w458371, hxz]
      obtain ⟨h1, h2⟩ := hIP.size l
      have h0 : 0 ≤ τ l := le_of_mul_le_mul_right (by rw [zero_mul]; exact (w045678 _).trans h1) w513829
      exact ⟨h1, h2.trans (by exact_mod_cast w284538), h0, by linarith⟩
    · rw [w554596]
      have h1 : w168457 (x (.inr l)) / J ≤ C := by
        rw [div_le_iff₀ w513829]
        exact hxC _
      exact ⟨(div_mul_cancel₀ _ w513829.ne').ge, h1.trans hKC, div_nonneg (w045678 _) w513829.le, by linarith⟩
  have w611728 : C * ρ * J ≤ w755656 * J := mul_le_mul_of_nonneg_right (by nlinarith) w513829.le
  have w192203 : ∀ q, (w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree ≤ K ∧
      (∀ m, w168457 ((w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ w755656 * J) ∧
      eval x (w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0 :=
    fun q => ⟨by exact_mod_cast (w795580 q).1.trans hKC, fun m => ((w795580 q).2 m).trans w611728, hrel q⟩
  have hdisc : w627752 F ≤ w755656 * J := w036293.trans (mul_le_mul_of_nonneg_right (by nlinarith) w513829.le)
  have hN1 : Algebra.norm ℤ (x (.inr (.inl 1))) ≠ 0 := Algebra.norm_ne_zero_iff.mpr w400817
  have w121220 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
    intro h0
    rw [h0, w991597, mul_zero] at hzu
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hγ']
  have w776970 : 0 ≤ d * (γ' + E * τ' (.inr (.inl 1))) ∧ d * (γ' + E * τ' (.inr (.inl 1))) + 1 / (K : ℝ) ≤
      ((1 : ℕ) : ℝ) * (v023688 (Algebra.norm ℤ (x (.inr (.inl 2)))) / J) := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (add_nonneg hγ' (mul_nonneg (Nat.cast_nonneg _)
      (hsize (.inr (.inl 1))).2.2.1)), ?_⟩
    rw [Nat.cast_one, one_mul, w554596, hx2, map_mul, map_pow, map_pow,
      w676886 (pow_ne_zero _ w121220) (pow_ne_zero _ hN1), w956097 w121220, w956097 hN1]
    exact w670050 hK2 w513829 hzu w128405 w346195
  have key : ∀ (p : ℕ) [Fact p.Prime] (ϕ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))),
      (∀ y, ∏ i, ϕ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (w080701.w702044 p))) →
      ¬ (p : ℤ) ∣ M * Algebra.norm ℤ P → K < p → ∀ i, w363468 p (w080701.w702044 p) n (specialize (ϕ i ∘ c) den)
        (fun l => specialize (ϕ i ∘ c) (num l)) e u (τ' ∘ .inl) γ' a a' κ E k := by
    intro p _ ϕ hnorm w729626 w344882 i
    rw [w491646]
    refine w225853 p (by omega) (fun h => w729626 (h.trans (dvd_mul_right _ _))) (ϕ i) ?_
    refine w951560 p (w080701.w702044 p) n α β _ (ϕ i ∘ (z ∘ .inl)) hn ?_
    rw [w127820 γ α _ _ (ϕ i) c (z ∘ .inl) den]
    exact hcoeff F d p ϕ _ hnorm (fun h => w729626 (h.trans w447533)) i
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨b₀⟩⟩
  · obtain ⟨p, hp, ϕ, w729626, w344882, hnorm, -⟩ := w193087 F hd J x
      (w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon) (fun _ => .inr (.inl 2))
      (fun _ => 1) τ' (fun _ => d * (γ' + E * τ' (.inr (.inl 1)))) (M * Algebra.norm ℤ P) hdisc
      (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) w192203 (fun _ _ => ⟨by show 1 ≤ K; omega, w776970⟩) w206482 w951294
    obtain ⟨-, -, -, -, h, w713276, hhom, -⟩ := key p ϕ hnorm w729626 w344882 ⟨0, w110546⟩
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp w713276
    obtain ⟨b, -⟩ := w084302 m (by_contra fun h' => hm (hhom.coeff_eq_zero h'))
    exact hμ.elim b
  have w888521 : r * J / 4 ≤ Real.log w := by
    have h1 := hm b₀ b₀
    have h2 := w045678 (x (.inr (.inr (.inr (b₀, b₀, true)))))
    linarith
  have w245665 : w168457 (x (.inr (.inl 3))) = Real.log w := by
    rw [hx3, ← Int.cast_natCast, (w947525 0 0).2.2.2.2.2.2.2.2.2, w154764 hw]
  have w226332 : v023688 (Algebra.norm ℤ (x (.inr (.inl 3)))) = d * Real.log w := by
    rw [hx3, v938391, hd, w956097 (by exact_mod_cast hw.ne'), w154764 hw]
  have w363802 : τ' (.inr (.inl 3)) = Real.log w / J := by rw [w554596, w245665]
  have hs0 : 0 ≤ Real.log w / J - r / 4 := by
    rw [sub_nonneg, le_div_iff₀ w513829]
    linarith
  have w970608 : Real.log w / J ≤ r + C := by
    rw [div_le_iff₀ w513829]
    exact w595197
  have w925897 : ∀ b i, τ' (.inr (.inr (.inr (b, i, true)))) ≤ Real.log w / J - r / 4 := by
    intro b i
    rw [w554596, div_le_iff₀ w513829, sub_mul, div_mul_cancel₀ _ w513829.ne']
    have := hm b i
    linarith
  have w850461 : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast w110546
    linarith
  obtain ⟨w142515, w654625, w829103⟩ : ∃ w142515 : ℕ → ℝ, w142515 0 = d * (γ' + E * τ' (.inr (.inl 1))) ∧ ∀ j, w142515 (j + 1) =
      c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))) :=
    ⟨fun j => match j with
      | 0 => d * (γ' + E * τ' (.inr (.inl 1)))
      | j + 1 => c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))), rfl, fun _ => rfl⟩
  have w398007 : ∀ j < d + 1, (if j = 0 then 1 else G (j - 1)) ≤ K ∧ 0 ≤ w142515 j ∧ w142515 j + 1 / (K : ℝ) ≤
      ((if j = 0 then 1 else G (j - 1) : ℕ) : ℝ) *
        (v023688 (Algebra.norm ℤ (x (.inr (.inl (if j = 0 then 2 else 3))))) / J) := by
    intro j hj
    rcases j with _ | j
    · rw [← w654625] at w776970
      exact ⟨by show 1 ≤ K; omega, w776970⟩
    · show G j ≤ K ∧ 0 ≤ w142515 (j + 1) ∧
        w142515 (j + 1) + 1 / (K : ℝ) ≤ (G j : ℝ) * (v023688 (Algebra.norm ℤ (x (.inr (.inl 3)))) / J)
      refine ⟨hKG j (by omega), ?_, ?_⟩
      · rw [w829103]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) w846707) (Finset.sum_nonneg fun i _ =>
          add_nonneg (mul_nonneg (by positivity) hs0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) w850461)
            (hsize _).2.2.1))
      · rw [w829103, w363802, w226332, mul_div_assoc]
        exact w192893 (by omega) hr w970608 hG j
  obtain ⟨p, hp, ϕ, w729626, w344882, hnorm, w307406⟩ := w193087 F hd J x
    (w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon)
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else G (j - 1)) τ' w142515
    (M * Algebra.norm ℤ P) hdisc (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) w192203 w398007 w206482 w951294
  have hdvd := hk₀ K w391713 γ α β σ μ den num e u mon τ' γ' (C + k) (Real.log w / J - r / 4) w142515 F c x p ϕ hnorm
    (fun i => w936500 _ _) w186609 w084302 (fun l => ⟨(hsize l).2.2.1, (hsize l).2.2.2⟩) w925897
    (key p ϕ hnorm w729626 w344882) w654625.ge (fun j _ => (w829103 j).ge) w307406
  have hx' : (fun l => x (.inl (.inl l))) = z ∘ .inl := funext fun l => hxz (.inl l)
  rw [hx'] at hdvd
  exact w729626 (dvd_mul_of_dvd_right hdvd M)

end w439130.v262029.w487073.w836271
