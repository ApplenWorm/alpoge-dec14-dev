module
public import P.M83086
public import P.M43165
public import P.M16045
public import P.M07825

@[expose] public section

noncomputable section
namespace w439130.w966260.Loc.v686540
open w604970 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core

theorem w085338 (w319278 : w802876) {γ σ ν η ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) {δ n w929975 w568087 k w772004 w790517 k' κ m J₀' Q' J₀ Q : ℕ} (hn : 0 < n) (hk : 0 < k) (w040182 : 𝒜.W.natDegree ≤ δ)
    (w510964 : ∀ f i, (𝒜.w646542 f i).natDegree ≤ δ) (w970366 : w227868 δ n w929975)
    {D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ} {M N : Option φ → ℕ}
    {b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ}
    (w632393 : ∀ f, w117238 (w575919 𝒜 δ f) (w929975 * w568087) (w475049 w929975 w568087 k) (D' f) (N f) (b' f))
    (hF : ∀ g, w331637 𝒜 δ k (w929975 * w568087) (N (some g)) g (D' (some g)) (b' (some g)) w772004)
    (hI : w389610 𝒜 δ k (N none) (D' none) (b' none) w790517) (hk' : 2 * k + 2 * w475049 w929975 w568087 k + 2 + w772004 + w790517 ≤ k')
    (hS : ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J → (∀ g, Q * v023688 (c g) ≤ J) → v665907 k' Q' J (w294026 c X (v198511 D' N)) ∧
      (∀ f w, v665907 k' Q' J (w294026 c X (w136368 D' N M b' f w))) ∧ ∀ w, v665907 k' Q' J (w294026 c X (w542889 D' N M w)))
    (w552858 : w679151 σ (w373012 ν ζ φ δ) (v696134 σ φ M) (Option φ) n k' κ m J₀' Q') (hJ₀ : J₀' + 2 * k + 2 * Q' * w790517 + 1 ≤ J₀)
    (hQ : 2 * Q' * w790517 + 1 ≤ Q) : v534810.w902329 𝒜 δ n (δ * (δ + 1) ^ 4 * (w929975 + 1)) w568087 k κ m J₀ Q := by
  classical
  let w469908 : Option (Option φ) → v696134 σ φ M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ := fun o =>
    o.elim (w136368 D' N M b' none) fun o' => o'.elim (w542889 D' N M) fun g => w136368 D' N M b' (some g)
  let w429100 : Option (Option φ) → w373012 ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  intro J c t w936480 w513829 hc w903666 w125360 hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ w779677 hWs w344271 w370961 hbv hPs w077374 w145976 hyv w525928
    w169087 w365541
  replace hS := hS J c w513829 hc
  have hJ' := (Nat.cast_le.2 hJ₀).trans w513829
  have hQ' := (Nat.cast_le (α := ℝ)).2 hQ
  push_cast at hJ' hQ'
  generalize (Q : ℝ) = w161096 at hc hyv w525928 hQ'
  have w340300 : (0 : ℝ) ≤ J₀' := Nat.cast_nonneg _
  have w254232 : (0 : ℝ) ≤ Q' * w790517 := by positivity
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have w632629 : 0 ≤ J := by linarith
  have w146387 : 1 ≤ w161096 := by linarith
  have w332728 : 0 < w161096 := by linarith
  have w277847 : ∀ g, v023688 (c g) ≤ J := fun g =>
    le_trans (le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) w146387) (hc g)
  have w462405 : w206157 𝒜 δ k J c t L ϑ := ⟨⟨w040182, w510964⟩, ⟨hJ1, w277847, w125360⟩, ⟨w903666, hD0, hsep⟩, ⟨w779677, hWs, w344271, w370961⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w w462405
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      w077374) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact w145976 q hq')
  choose w278467 w450578 w569949 w327811 w980250 using hY
  set h := J / w161096 with hh
  have w767044 : 0 ≤ h := div_nonneg w632629 w332728.le
  obtain ⟨w001217, w282582, w142303, w026284, w038656⟩ := hI J c t L ϑ τ h w462405 w767044 (fun i => w406695 w332728 (hyv i))
    (fun i => w406695 w332728 (w525928 i))
  let t' : σ ⊕ w373012 ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim w001217 w278467 s.2))
  have w031917 : t' ∘ w570199 = t := by funext l; rcases l with l | l <;> rfl
  have w861065 : ∀ f, w294026 c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (w038656 t' w031917 fun _ => rfl).1
    | some g => exact (w980250 g t' w031917 fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : w294026 c t' (v198511 D' N) ≠ 0 := by
    rw [w246305, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (w861065 f)
  have w546108 : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at w370961
      simp [w634623] at w370961
    · exact h0
  have w058584 : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine w552858 J t' (w294026 c X (v198511 D' N)) (fun o w => w294026 c X (w469908 o w)) w429100
    (fun q => if q ∈ Ps then some (cls q) else none) w936480 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (w125360 (.inl l)).trans (mul_le_mul_of_nonneg_right w058584 w632629)
    · exact (w125360 (.inr l)).trans (mul_le_mul_of_nonneg_right w058584 w632629)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (w282582 v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : w790517 ≤ k')) w632629)
    · exact (w450578 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : w772004 ≤ k')) w632629)
  · exact hS.1
  · rintro (_ | _ | g) w'
    exacts [hS.2.1 none w', hS.2.2 w', hS.2.1 (some g) w']
  · rw [w392619]
    exact hden
  · rintro (_ | _ | g)
    · exact w142303
    · exact one_ne_zero
    · exact w569949 g
  · intro q w'
    rw [w392619, w392619]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (w294026 c t' (w136368 D' N M b' (some (cls q)) (.inl s)) / w294026 c t' (v198511 D' N))
        rw [w682802 D' N M b' c t' hu w861065]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (w980250 (cls q) t' w031917 fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (w294026 c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (w294026 c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (w294026 c t' (w542889 D' N M (.inr (.inl l))) / _)
        rw [w275500 D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (w294026 c t' (w542889 D' N M (.inr (.inr ()))) / _)
        rw [w087444 D' N M c t' hu hden]
        simp
  · have w188451 : 2 * ((Q' : ℝ) * w790517) ≤ w161096 := by linarith
    have e2 : h * w161096 = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (w790517 * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left w188451 w767044]
    intro w'
    rw [w392619, w392619]
    have hbound : |((w294026 c t' (w469908 none w') / w294026 c t' (v198511 D' N) : ℚ) : ℝ)| ≤ Real.exp (w790517 * (h + 1)) := by
      rcases w' with s | l
      · show |((w294026 c t' (w136368 D' N M b' none (.inl   s)) / w294026 c t' (v198511 D' N) : ℚ) : ℝ)| ≤ _
        rw [w682802 D' N M b' c t' hu w861065]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (w038656 t' w031917 fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((w294026 c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((w294026 c t' (w469908 none w')      / w294026 c t' (v198511 D' N) : ℚ) : ℝ)| ≤ Real.exp (w790517 * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((w294026 c t'          (w469908 none w') / w294026 c t' (v198511 D' N) : ℚ) : ℝ)|)
        ≤ Q' * (w790517 * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (w790517 * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (w429100 (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (w278467 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have w220495 : ∀ q ∈ Ps, (w628036 (w q) q (𝒜.v996149 c t ϑ (cls q)) - 1 -
        if 𝒜.w598983 (cls q) then ((δ * (δ + 1) ^ 4 * (w929975 + 1) : ℕ) : ℝ) * (w568087 + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (w278467 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := w327811 (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (w046811 δ (𝒜.w598983 (cls q)) : ℝ) * (((w929975 * w568087 : ℕ) : ℝ) + 1) ≤
          if 𝒜.w598983 (cls q) then ((δ * (δ + 1) ^ 4 * (w929975 + 1) : ℕ) : ℝ) * (w568087 + 1) else 0 := by
        unfold w046811
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ w929975 := Nat.cast_nonneg _
          have w336326 : (0 : ℝ) ≤ w568087 := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd w336326]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum w220495
    have w478490 : 0 < ‖τ (𝒜.v996149 c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have w817816 : 0 < |(w001217 (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast w142303)
    have w463900 : Real.log |(w001217 (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.v996149 c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero w478490.ne']
      exact Real.log_le_log w817816 w026284
    have w667311 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
    have w053627 : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have w506181 : 2 * (k : ℝ) ≤ J := by linarith
    have w157548 : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left w632629 (by positivity) w053627
    have w117673 : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((w001217 (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right w058584 w632629)
  · intro p _ hp w729626
    obtain ⟨Q₀, R, w307765, w305288, hR⟩ := w365541 p (by omega) w729626
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (w357961.w080701.w702044 p) Ω] [CharP Ω p]
        (x : w300491 p (σ ⊕ w373012 ν ζ φ δ) Ω) (r : w300491 p (Fin (M f)) Ω), (w294026 c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, w294026 c x (D' f) ^ N f * r a = w294026 c x (b' f a)) →
        ∃ R' ∈ w271546 p (fun _ : Fin (M f) => n) (w357961.w080701.w702044 p) 1 ((2 * w475049 w929975 w568087 k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (w238639 f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => w970366 γ σ ν η ζ φ 𝒜 w568087 k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn w546108 (fun i => w510964 _ i) (w632393 f) w903666 (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * w475049 w929975 w568087 k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * w475049 w929975 w568087 k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have w394419 : ∀ o : Option (Option φ), ∃ R' ∈ w271546 p (fun _ : v696134 σ φ M => n) (w357961.w080701.w702044 p) 1 (k' : ℝ),
        w049283 p n (w294026 c X (v198511 D' N)) (fun w => w294026 c X (w469908 o w)) (w429100 o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := w719033 D' N M b' c w319278 n hn none Q₀ _ (hprime none)
        exact ⟨R', w579604 hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := w367687 D' N M c w319278 n hn Q₀ k w305288
        exact ⟨R', w579604 hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := w719033 D' N M b' c w319278 n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', w579604 hK1 h1, h2⟩
    choose w259403 w015288 using w394419
    exact ⟨Q₀, w259403, w307765, w579604 w058584 w305288, w015288⟩

theorem w670171 {γ ι : Type} [Fintype γ] {F : MvPolynomial (γ ⊕ ι) ℤ} {s g Q T : ℕ} {J : ℝ} {c : γ → ℤ}
    (hF : v534810.v992012 s F) (hγ : Fintype.card γ ≤ g) (hT : 2 * Q * s * (g + 1) ≤ T) (w513829 : T ≤ J)
    (hc : ∀ x, T * v023688 (c x) ≤ J) : v665907 s Q J (w294026 c X F) := by
  refine ⟨(w462489 c F).trans hF.1, fun a => ?_⟩
  have w702372 : ∀ x, 0 ≤ v023688 (c x) := fun x => Real.log_nonneg (le_max_left _ _)
  have S0 : 0 ≤ ∑ x, v023688 (c x) := Finset.sum_nonneg fun x _ => w702372 x
  have h₁ : v023688 ((w294026 c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤ s + s * ∑ x, v023688 (c x) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity))
      ((w009250 c F a).trans ?_))
    rw [Real.exp_add, Finset.mul_sum, Real.exp_sum]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun x _ => ?_) (by positivity) (by positivity)
    · rw [← mul_one (s : ℝ), Real.exp_nat_mul]
      exact le_trans (by exact_mod_cast hF.2) (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) s)
    · rw [Real.exp_nat_mul, v023688, Real.exp_log (by positivity)]
      exact pow_le_pow_right₀ (le_max_left _ _) hF.1
  have hT' : (2 * Q * s * (g + 1) : ℝ) ≤ T := by exact_mod_cast hT
  have w847787 : 0 ≤ J := (Nat.cast_nonneg T).trans w513829
  have h₂ : T * ∑ x, v023688 (c x) ≤ (g + 1) * J := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ J fun x _ => hc x).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ.trans g.le_succ) w847787
  have h₃ : 2 * Q * s * ∑ x, v023688 (c x) ≤ J := le_of_mul_le_mul_left
    (a := (g : ℝ) + 1) (by linarith [mul_le_mul_of_nonneg_right hT' S0]) (by positivity)
  have h₄ : (0 : ℝ) ≤ Q * s * g := by positivity
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) Q)]

theorem w721313 {ι : Type} (v : ι) : v534810.v992012 1 (X v : MvPolynomial ι ℤ) :=
  ⟨(totalDegree_X v).le, (w930355.w289370 _ _).trans_le (by norm_num)⟩

theorem w903527 {ι ι' : Type} (f : ι → ι') {g G : ℕ} (hG : g ≤ G) {P : MvPolynomial ι ℤ} (h : v534810.v992012 g P) :
    v534810.v992012 G (rename f P) := by
  refine (w049140 ι').mono ⟨(totalDegree_rename_le f P).trans h.1, le_trans ?_ h.2⟩ hG
  conv_lhs => rw [P.as_sum, map_sum]
  refine (w930355.w856059 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, w930355.w289370]

theorem w862957 {γ σ ν η ζ φ : Type} {𝒜 : w851393 γ (σ ⊕ ν) η ζ φ} {δ g G : ℕ} (h : v534810.w381917 g 𝒜) (hδ : δ ≤ g)
    (hG : g + 1 ≤ G) (f : Option φ) : (w575919 𝒜 δ f).v992012 G := by
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7⟩ := h
  have up : ∀ {q}, v534810.w596923 g q → v534810.w596923 G (q.map
      (rename (R := ℤ) (Sum.map (id : γ → γ) (w570199 (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact w903527 _ (by omega) (hq.2 k)⟩
  have var : ∀ v, v534810.v992012 G (X v : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ) := fun v =>
    (w049140 _).mono (w721313 v) (by omega)
  have new : ∀ v : Fin δ → γ ⊕ (σ ⊕ w373012 ν ζ φ δ),
      v534810.w596923 G (∑ k : Fin δ, Polynomial.C (X (v k) : MvPolynomial _ ℤ) * Polynomial.X ^ (k : ℕ)) := fun v =>
    ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega), fun k => by
      rw [Polynomial.finset_sum_coeff]
      refine (w049140 _).mono ((w049140 _).v812981 (a := 1) (c := δ) _ _ (by simp) fun j _ => ?_) (by omega)
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      exacts [w721313 _, (w049140 _).v665726 1]⟩
  exact ⟨⟨w903527 _ (by omega) h1, var _, var _⟩, ⟨up h2, up (h3 _), new _⟩, fun j => up (h4 _ j),
    fun i => ⟨up (h5 _ i), up (w911673 _ i), up (h7 _ i), new _, new _⟩⟩

variable (w929975 : ℕ → ℕ → ℕ) (w772004 w790517 ce : ℕ → ℕ)

def w201277 (δ n : ℕ) : ℕ := δ * (δ + 1) ^ 4 * (w929975 δ n + 1)
def w351058 (g : ℕ) : ℕ := w929975 g g * g + w475049 (w929975 g g) g g + g + 1
def w385048 (g : ℕ) : ℕ :=
  (g + 1) * ((ce (w351058 w929975 g) + 1) * ce (w351058 w929975 g)) + 2 * ce (w351058 w929975 g) + 2
def w705518 (g : ℕ) : ℕ :=
  2 * w351058 w929975 g + w772004 (w351058 w929975 g) + w790517 (w351058 w929975 g) + w385048 w929975 ce g
def w815969 (g : ℕ) : ℕ :=
  2 * w705518 w929975 w772004 w790517 ce g * (g + 1) + (g + 1) * (g * (2 * g) + (g + 2)) + (g + 1) * ce (w351058 w929975 g) + 6 * g + 4

variable {w929975 w772004 w790517 ce}

theorem w969914 (w319278 : w802876) (hP : ∀ δ n, w227868 δ n (w929975 δ n)) (w970366 : ∀ δ n g, δ ≤ g → n ≤ g → w929975 δ n ≤ w929975 g g)
    (hF : w023548 w772004) (hI : w969866 w790517) (hC : w616844 ce) :
    v534810.w204466 (w201277 w929975) (w815969 w929975 w772004 w790517 ce) := by
  classical
  intro w927159 w668957 w887421 δ n γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 w568087 k g m hn hk w040182 w510964 hg hA
  have c1 := w970366 δ n g (by omega) (by omega)
  have c2 : w929975 δ n * w568087 ≤ w929975 g g * g := Nat.mul_le_mul c1 (by omega)
  have w915672 : w475049 (w929975 δ n) w568087 k ≤ w475049 (w929975 g g) g g := by
    unfold w475049
    gcongr <;> omega
  simp only [v534810.w509768, Function.comp]
  obtain ⟨S, hS⟩ : ∃ S, S = w815969 w929975 w772004 w790517 ce g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = w705518 w929975 w772004 w790517 ce g := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = w385048 w929975 ce g := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = w351058 w929975 g := ⟨_, rfl⟩
  rw [← hS]
  rw [w815969, ← hK, ← hG] at hS
  rw [w705518, ← hs, ← hG] at hK
  rw [w385048, ← hG] at hs
  rw [w351058] at hG
  have poly : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}, v534810.w596923 g q → v534810.w596923 G q := fun h =>
    ⟨h.1.trans (by omega), fun i => (w049140 _).mono (h.2 i) (by omega)⟩
  have hA' : v534810.w381917 G 𝒜 := ⟨(w049140 _).mono hA.1 (by omega), poly hA.2.1, fun f => poly (hA.2.2.1 f),
    fun f i => poly (hA.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.2.1 f i),
    fun f i => poly (hA.2.2.2.2.2.2 f i)⟩
  choose D' M N b' w632393 hM hN hD hb using fun f : Option φ => hC _ η ζ (w575919 𝒜 δ f) (w929975 δ n * w568087) (w475049 (w929975 δ n) w568087 k) G
    (𝒜.monic.1.map _) (fun i => (𝒜.monic.2 _ i).map _) (by omega) (w862957 hA (by omega) (by omega) f)
  have w162877 : Fintype.card (Option φ) ≤ g + 1 := by rw [Fintype.card_option]; omega
  have w305071 : 2 * K + 2 * K * g ≤ 2 * K * (g + 1) := le_of_eq (by ring)
  have w552858 := w887421 σ (w373012 ν ζ φ δ) (v696134 σ φ M) (Option φ) n K S m hn (by omega) (by
    have h₁ : ∑ f, M f ≤ (g + 1) * ce G :=
      (Finset.sum_le_card_nsmul _ _ _ fun f _ => hM f).trans (Nat.mul_le_mul_right _ w162877)
    have h₂ : (Fintype.card φ + 1) * (Fintype.card ζ * (2 * δ) + (δ + 2)) ≤ (g + 1) * (g * (2 * g) + (g + 2)) := by
      gcongr <;> omega
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_sigma,
      Fintype.card_unit]
    omega)
  generalize w668957 S m = T at w552858 ⊢
  have t1 : T * (2 * w790517 G + 1) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have t2 : T * (2 * K * (g + 1)) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hk₂ : 0 < w475049 (w929975 δ n) w568087 k := Nat.succ_pos _
  refine w085338 w319278 𝒜 hn hk w040182 w510964 (hP δ n) w632393
    (fun f => hF γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G f _ _ hA' (by omega) hk₂ (w632393 _))
    (hI γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G _ _ hA' (by omega) hk₂ (w632393 _)) (by omega) (fun J c w513829 hc => ?_) w552858
    (by linarith [show 2 * k + 1 ≤ S by omega]) (by linarith [show 1 ≤ S by omega, Nat.zero_le T])
  have w373745 : ∀ {a} {F : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ}, (w049140 _).F a F → a ≤ K → v665907 K T J (w294026 c X F) :=
    fun h ha => w670171 ((w049140 _).mono h ha) (by omega : Fintype.card γ ≤ g) (by linarith [Nat.zero_le S]) w513829 hc
  have prod : ∀ t : Finset (Option φ), (w049140 _).F ((g + 1) * ((ce G + 1) * ce G)) (∏ f ∈ t, D' f ^ (N f + 1)) :=
    fun t => (w049140 _).v227210 _ _ ((Finset.card_le_univ t).trans w162877) fun f _ =>
      (w049140 _).pow (hD f) (Nat.succ_le_succ (hN f))
  have den := (w049140 _).mul (w721313 w146250) (prod Finset.univ)
  refine ⟨w373745 den (by omega), ?_, ?_⟩
  · rintro f (w | w)
    · rw [w136368, Sum.elim_inl]
      split_ifs
      · exact w373745 ((w049140 _).mul ((w049140 _).mul ((w049140 _).mul (w721313 _) (hb _ _)) (hD _)) (prod _)) (by omega)
      · exact w373745 ((w049140 _).v665726 0) K.zero_le
    · exact w373745 ((w049140 _).v665726 0) K.zero_le
  · rintro (w | w | w)
    exacts [w373745 ((w049140 _).v665726 0) K.zero_le, w373745 ((w049140 _).mul den (w721313 _)) (by omega),
      w373745 (prod _) (by omega)]

end w439130.w966260.Loc.v686540
