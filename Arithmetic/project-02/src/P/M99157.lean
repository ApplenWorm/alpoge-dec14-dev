import P.M74189

noncomputable section
namespace w439130.w618655.w947864
open w902588 w824234 V.w052580
open scoped NNReal Classical IntermediateField

section
variable {Ω : Type} [Field Ω]

def w021292 (b : Valuation Ω ℝ≥0) : AbsoluteValue Ω ℝ where
  toFun a := (b a : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := (b x).2
  eq_zero' x := by simp only [NNReal.coe_eq_zero, Valuation.zero_iff]
  add_le' x y := by
    have h' : (b (x + y) : ℝ) ≤ max (b x : ℝ) (b y) := by exact_mod_cast b.map_add x y
    exact h'.trans (max_le_add_of_nonneg (b x).2 (b y).2)

theorem w545674 (b : Valuation Ω ℝ≥0) (a : Ω) : w021292 b a = (b a : ℝ) := rfl

theorem w753649 (b : Valuation Ω ℝ≥0) : IsNonarchimedean (w021292 b) := fun x y => by
  rw [w545674, w545674, w545674]
  exact_mod_cast b.map_add x y

theorem w987527 (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

end

section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def w087351 : v752461 L t := ⟨⊥, inferInstance⟩

theorem w022602 (b : w267866 L t) (c : L) : (b.1 (algebraMap L Ω c) : ℝ) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; simp
  · rw [b.2.1 c hc]; simp

variable (w878357 : w476863 L t)
include w878357

theorem w573892 {φ ψ : w267866 L t → ℝ} (hφ : v114827 φ) (hψ : v114827 ψ) :
    v463997 (fun b => φ b + ψ b) = v463997 φ + v463997 ψ := w878357.w327158.add φ ψ hφ hψ

theorem w064075 (c : ℝ) {φ : w267866 L t → ℝ} (hφ : v114827 φ) : v463997 (fun b => c * φ b) = c * v463997 φ :=
  w878357.w327158.smul c φ hφ

theorem w132437 {φ ψ : w267866 L t → ℝ} (hφ : v114827 φ) (hψ : v114827 ψ) (h : ∀ b, φ b ≤ ψ b) :
    v463997 φ ≤ v463997 ψ := by
  have hn : v114827 fun b => (-1 : ℝ) * φ b := w878357.map₂ (fun u _ => (-1) * u) φ φ (by norm_num) hφ hφ
  have hs : v114827 fun b => ψ b + (-1 : ℝ) * φ b :=
    w878357.map₂ (fun u v => u + v) ψ (fun b => (-1 : ℝ) * φ b) (by norm_num) hψ hn
  have h1 : 0 ≤ v463997 fun b => ψ b + (-1 : ℝ) * φ b :=
    w878357.w327158.nonneg _ hs fun b => by
      have := h b
      show (0 : ℝ) ≤ ψ b + (-1) * φ b
      linarith
  rw [w573892 w878357 hψ hn, w064075 w878357 (-1) hφ] at h1
  linarith

theorem w841011 {φ : w267866 L t → ℝ} (hs : v114827 φ) (h0 : ∀ b, 0 ≤ φ b) (w277002 : w267866 L t) (w055743 : 0 < φ w277002) :
    0 < v463997 φ := by
  obtain ⟨⟨N, hN⟩, w789970⟩ := hs
  obtain ⟨hu, -, -⟩ := w878357.w405995 N w277002
  have hind : v114827 fun b => if w267866.w694117 N w277002 b then w277002.v791575 N else 0 := by
    refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
    · have : w267866.w694117 N w277002 b ↔ w267866.w694117 N w277002 b' :=
        ⟨fun h1 a ha => (h1 a ha).trans (h a ha), fun h1 a ha => (h1 a ha).trans (h a ha).symm⟩
      simp only [this]
    · obtain ⟨c, hc, hc'⟩ := w878357.off N w277002
      exact ⟨c, hc, fun b hb => if_neg (hc' b hb)⟩
  have w225198 := w878357.w327158.place N w277002
  have hfin : (0 : ℝ) < Module.finrank L⟮t⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hc : 0 < φ w277002 / w277002.v791575 N := div_pos w055743 hu
  have hle : ∀ b, φ w277002 / w277002.v791575 N * (if w267866.w694117 N w277002 b then w277002.v791575 N else 0) ≤ φ b := by
    intro b
    split_ifs with h
    · rw [← hN w277002 b h, div_mul_cancel₀ _ hu.ne']
    · rw [mul_zero]; exact h0 b
  have w387345 : v114827 fun b => φ w277002 / w277002.v791575 N * (if w267866.w694117 N w277002 b then w277002.v791575 N else 0) :=
    w878357.map₂ (fun u _ => φ w277002 / w277002.v791575 N * u) _ _ (by simp) hind hind
  have hm := w132437 w878357 w387345 ⟨⟨N, hN⟩, w789970⟩ hle
  rw [w064075 w878357 _ hind, w225198] at hm
  have : 0 < φ w277002 / w277002.v791575 N * (1 / (Module.finrank L⟮t⟯ N.1 : ℝ)) := mul_pos hc (by positivity)
  linarith

theorem w161147 {r : ℕ} (a : Fin r → Ω) (ha : ∃ i, a i ≠ 0) :
    v114827 fun b : w267866 L t => Real.log (⨆ i, (b.1 (a i) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨N', -, hN', -⟩ := w878357.level w087351 (Finset.univ.image a)
    refine ⟨N', fun b b' h => ?_⟩
    have : ∀ i, (b.1 (a i) : ℝ) = b'.1 (a i) := fun i => by
      rw [h (a i) (hN' _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))]
    simp only [this]
  · have w264725 : ∀ s : Finset (Fin r),
        w181039 fun b : w267866 L t => ∀ i ∈ s, a i ≠ 0 → b.1 (a i) = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_ne_zero, fun _ _ i hi => absurd hi (by simp)⟩
      | insert j s hj ih =>
        have hj' : w181039 fun b : w267866 L t => a j ≠ 0 → b.1 (a j) = 1 := by
          by_cases h : a j = 0
          · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
          · exact ⟨a j, h, fun b hb _ => hb⟩
        obtain ⟨c, hc, hc'⟩ := w878357.both _ _ ih hj'
        exact ⟨c, hc, fun b hb i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact (hc' b hb).2
          · exact (hc' b hb).1 i hi⟩
    obtain ⟨c, hc, hc'⟩ := w264725 Finset.univ
    refine ⟨c, hc, fun b hb => ?_⟩
    have h1 : ∀ i, (b.1 (a i) : ℝ) ≤ 1 := fun i => by
      by_cases h : a i = 0
      · rw [h, map_zero]; simp
      · rw [hc' b hb i (Finset.mem_univ i) h]; simp
    obtain ⟨i0, w802658⟩ := ha
    haveI : Nonempty (Fin r) := ⟨i0⟩
    have : (⨆ i, (b.1 (a i) : ℝ)) = 1 := by
      refine le_antisymm (ciSup_le h1) ?_
      have := le_ciSup (Set.finite_range fun i => (b.1 (a i) : ℝ)).bddAbove i0
      rw [hc' b hb i0 (Finset.mem_univ _) w802658] at this
      simpa using this
    show Real.log (⨆ i, (b.1 (a i) : ℝ)) = 0
    rw [this, Real.log_one]

theorem w762885 (w473844 : w325526) (hB : v696127 L t) : ∃ b : w267866 L t, 1 < (b.1 t : ℝ) := by
  have w217862 : Nonempty (w267866 L t) := by
    obtain ⟨w459568, π, hπ, -⟩ := w878357.w683356 (w087351 (L := L) (t := t))
    haveI := w459568
    haveI : Infinite (w877358 L (w087351 (L := L) (t := t)).1) := w473844.w807625 L _
    obtain ⟨P⟩ := (inferInstance : Nonempty (w877358 L (w087351 (L := L) (t := t)).1))
    obtain ⟨b, -⟩ := hπ P
    exact ⟨b⟩
  obtain ⟨b⟩ := w217862
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨b, ?_⟩
    by_contra hle
    push_neg at hle
    have := Real.log_nonpos (NNReal.coe_nonneg _) hle
    unfold w553964 at h
    linarith
  · have w713276 : t - algebraMap L Ω c ≠ 0 := fun h0 =>
      hB.trans (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap c)
    obtain ⟨w983679, w850081⟩ := w878357.product _ w713276
    have hex : ∃ b' : w267866 L t, w553964 (b'.1 (t - algebraMap L Ω c)) < 0 := by
      by_contra hno
      push_neg at hno
      have := w841011 w878357 w983679 hno b (by rw [hc]; norm_num)
      linarith
    obtain ⟨b', hb'⟩ := hex
    refine ⟨b', ?_⟩
    have h1 : 1 < (b'.1 (t - algebraMap L Ω c) : ℝ) := by
      by_contra hle
      push_neg at hle
      have := Real.log_nonpos (NNReal.coe_nonneg _) hle
      unfold w553964 at hb'
      linarith
    have h3 := w022602 b' c
    have h4 : (b'.1 (t - algebraMap L Ω c) : ℝ) ≤ max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) := by
      exact_mod_cast b'.1.map_sub t (algebraMap L Ω c)
    by_contra hle
    push_neg at hle
    have : max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) ≤ 1 := max_le hle h3
    linarith

end

end w947864

open w902588 w947864 in
theorem w958836 : w369094 := by
  intro w473844 w245618 w714355 L Ω _ _ _ τ hB r n N x γ w372514 hneg
  have w878357 := w245618.mean L Ω τ hB
  haveI := hB.char
  obtain ⟨f, w029106, hf⟩ := hneg
  have hs : ∃ i : Fin r, x (2 * (i : ℕ)) ≠ 0 := let ⟨i, hi, h⟩ := w372514.1; ⟨⟨i, hi⟩, h⟩
  have ht : ∃ i : Fin r, x (2 * (i : ℕ) + 1) ≠ 0 := let ⟨i, hi, h⟩ := w372514.2; ⟨⟨i, hi⟩, h⟩
  haveI : Nonempty (Fin r) := ⟨hs.choose⟩
  have w551961 : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have hA := w161147 w878357 (fun i : Fin r => x (2 * (i : ℕ))) hs
  have hC := w161147 w878357 (fun i : Fin r => x (2 * (i : ℕ) + 1)) ht
  obtain ⟨w827350, hmf⟩ := w878357.product f w029106
  obtain ⟨w479874, -⟩ := w878357.product τ w551961
  have hBf : v114827 fun b : w267866 L τ => (-1 : ℝ) * w553964 (b.1 f) :=
    w878357.map₂ (fun u _ => (-1) * u) _ _ (by norm_num) w827350 w827350
  have hP : v114827 fun b : w267866 L τ => max 0 ((-1 : ℝ) * w553964 (b.1 τ)) :=
    w878357.map₂ (fun u _ => max 0 ((-1) * u)) _ _ (by norm_num) w479874 w479874
  have w253498 : v463997 (fun b : w267866 L τ => (-1 : ℝ) * w553964 (b.1 f)) = 0 := by
    rw [w064075 w878357 (-1) w827350, hmf, mul_zero]
  have w780938 : 0 < v463997 fun b : w267866 L τ => max 0 ((-1 : ℝ) * w553964 (b.1 τ)) := by
    obtain ⟨w277002, w055743⟩ := w762885 w878357 w473844 hB
    refine w841011 w878357 hP (fun b => le_max_left _ _) w277002 ?_
    have : 0 < Real.log (w277002.1 τ : ℝ) := Real.log_pos w055743
    refine lt_max_of_lt_right ?_
    unfold w553964
    linarith
  have hfac : ∀ b : w267866 L τ, w021292 b.1 ((N + 1).factorial : Ω) = 1 := fun b => by
    rw [w545674, ← map_natCast (algebraMap L Ω),
      b.2.1 _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), NNReal.coe_one]
  have w167635 : ∀ b : w267866 L τ, (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) +
      (-1 : ℝ) * w553964 (b.1 f) + max 0 ((-1 : ℝ) * w553964 (b.1 τ)) ≤
        (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) := by
    intro b
    obtain ⟨l, hl⟩ : ∃ l : Fin r, (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ) := exists_eq_ciSup_of_finite
    obtain ⟨i, hi⟩ : ∃ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) := exists_eq_ciSup_of_finite
    have w735590 : 0 < (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) := by
      obtain ⟨j, hj⟩ := ht
      rw [hl]
      exact (w987527 b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) (Set.finite_range _).bddAbove j)
    have w871604 : 0 < (b.1 (x (2 * (i : ℕ))) : ℝ) := by
      obtain ⟨j, hj⟩ := hs
      rw [hi]
      exact (w987527 b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ))) : ℝ)) (Set.finite_range _).bddAbove j)
    have w326185 : x (2 * (l : ℕ) + 1) ≠ 0 := fun h => by rw [h, map_zero] at w735590; simp at w735590
    have w670555 := w987527 b.1 w029106
    have w511562 := w987527 b.1 w551961
    have key : ∀ e ≤ 1, (b.1 f : ℝ) * (b.1 (x (2 * (i : ℕ))) : ℝ) ^ n * (b.1 τ : ℝ) ^ e ≤
        (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) ^ n := by
      intro e he
      rcases hf l l.2 i i.2 e he with h | hc
      · exact absurd h w326185
      have hz : ∀ u, w021292 b.1 (if u % 2 = 0 then algebraMap L Ω (γ (u / 2))
          else v036057 r x u / x (2 * (l : ℕ) + 1)) ≤ 1 := by
        intro u
        rw [w545674]
        split_ifs with hu
        · exact w022602 b (γ (u / 2))
        · unfold v036057
          split_ifs with hu2
          · obtain ⟨j, rfl⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
            have hj : j < r := by omega
            rw [map_div₀, NNReal.coe_div, div_le_one w735590]
            have := le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))
              (Set.finite_range _).bddAbove ⟨j, hj⟩
            rw [← hl] at this
            exact this
          · rw [zero_div, map_zero]; simp
      have := (w714355.le (w021292 b.1) hc hz).2 (w753649 b.1)
      rw [hfac, one_mul, w545674, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow] at this
      push_cast at this
      rwa [div_le_one (pow_pos w735590 n)] at this
    have w450000 := key 0 (by norm_num)
    have w456038 := key 1 le_rfl
    simp only [pow_zero, mul_one, pow_one] at w450000 w456038
    have w702372 := Real.log_le_log (by positivity) w450000
    have l1 := Real.log_le_log (by positivity) w456038
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at w702372
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at l1
    rw [← hi, ← hl]
    unfold w553964
    rcases le_total (Real.log (b.1 τ : ℝ)) 0 with hθ | hθ
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  have h1 : v114827 fun b : w267866 L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) :=
    w878357.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hA hA
  have h2 := w878357.map₂ (fun u v => u + v) _ _ (by simp) h1 hBf
  have h3 := w878357.map₂ (fun u v => u + v) _ _ (by simp) h2 hP
  have h4 : v114827 fun b : w267866 L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) :=
    w878357.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hC hC
  have hm := w132437 w878357 h3 h4 w167635
  rw [w573892 w878357 h2 hP, w573892 w878357 h1 hBf, w064075 w878357 _ hA, w064075 w878357 _ hC, w253498] at hm
  show v463997 (fun b : w267866 L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) <
    v463997 (fun b : w267866 L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)))
  by_contra hcon
  push_neg at hcon
  have : (n : ℝ) * v463997 (fun b : w267866 L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))) ≤
      (n : ℝ) * v463997 (fun b : w267866 L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) :=
    mul_le_mul_of_nonneg_left hcon (Nat.cast_nonneg n)
  linarith

end w439130.w618655
