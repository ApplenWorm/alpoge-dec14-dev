module
public import P.M21670

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

private def w853167 (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (w098135 g M) k →
    (∀ (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      w751571 g L (ρ * k) (fun τ => aeval (w923273 σ ζ τ) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → aeval (w167748 M τ) G = 0

private abbrev w709563 (g M : ℕ) : Type :=
  {p : (w935068 g M ≃ w935068 g M) × (w935068 g M → ℂ) //
    ∀ c, p.2 c ^ (8 * M ^ 2) = 1}

private theorem w181329 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    w923273 (Equiv.refl (w935068 g M)) (fun _ => 1) τ = w167748 M τ := by
  funext x
  cases x <;> simp [w923273, w167748]

private theorem w216680 {g L : ℕ} {t t' : ℝ}
    {F : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : t' ≤ t) (hF : w751571 g L t F) :
    w751571 g L t' F := by
  obtain ⟨a, ha, hs⟩ := hF
  exact ⟨a, fun T hT => ⟨(ha T hT).1, h.trans (ha T hT).2⟩, hs⟩

private theorem w006207 {g M k : ℕ}
    {G : MvPolynomial (w935068 g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : w935068 g M → w935068 g M ⊕ Frame g M) G).IsWeightedHomogeneous
      (w098135 g M) k := by
  rw [← G.support_sum_monomial_coeff, map_sum]
  simp_rw [rename_monomial]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
  simp [w098135]

private theorem w391341 {g M L : ℕ} {ρ : ℝ} (h : w853167 g M L ρ) :
    w478860 g M L ρ := by
  intro k G hk hG w354342 τ hτ
  have e : ∀ (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ),
      (fun τ => aeval (w923273 σ ζ τ)
        (rename (Sum.inl : w935068 g M → w935068 g M ⊕ Frame g M) G)) =
        fun τ => eval (fun c => ζ c * w667951 M τ (σ c)) G := by
    intro σ ζ
    funext τ
    rw [aeval_rename]
    rfl
  have w573381 := h k _ hk (w006207 hG)
    (fun σ ζ hζ => by rw [e σ ζ]; exact w354342 σ ζ hζ) τ hτ
  rw [aeval_rename] at w573381
  exact w573381

private theorem w896963 {M L : ℕ} : w853167 0 M L 1 := by
  intro k G hk _ w354342 τ hτ
  obtain ⟨a, ha, hsum⟩ := w354342 (Equiv.refl _) (fun _ => 1) (fun _ => one_pow _)
  have hz : ∀ T, a T = 0 := by
    intro T
    by_contra hT
    have ht := (ha T hT).2
    simp only [w051544, Finset.univ_eq_empty, Finset.sum_empty, Int.cast_zero,
      one_mul] at ht
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h0 : HasSum (fun T : w574215 0 → ℤ => a T *
      exp (2 * Real.pi * I * (∑ p : w574215 0, (T p : ℂ) * τ p.1.1 p.1.2) / L)) 0 := by
    simp [hz]
  have w573381 : aeval (w923273 (Equiv.refl _) (fun _ => 1) τ) G = 0 := (hsum τ hτ).unique h0
  rwa [w181329] at w573381

private theorem w402707 {g M : ℕ} (hM : 0 < M) : Finite (w709563 g M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  let e : w709563 g M → (w935068 g M ≃ w935068 g M) ×
      (w935068 g M → (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset) :=
    fun p => (p.1.1, fun c => ⟨p.1.2 c, by
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]; exact p.2 c⟩)
  refine Finite.of_injective e ?_
  rintro ⟨⟨σ, ζ⟩, hζ⟩ ⟨⟨σ', ζ'⟩, hζ'⟩ w214820
  simp only [e, Prod.mk.injEq] at w214820
  obtain ⟨h1, h2⟩ := w214820
  subst h1
  have : ζ = ζ' := funext fun c => congrArg Subtype.val (congrFun h2 c)
  subst this
  rfl

private theorem w509389 (w301784 : w826121) (hI : w998009) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) {h : ℂ}
    (hh : h ^ 2 = (w072645 γ τ).det) {k : ℕ} {x y : ℂ} (hxy : x = h ^ k * y) :
    ‖x‖ * ((w078386 γ τ).map Complex.im).det ^ ((k : ℝ) / 4) =
      ‖y‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4) := by
  have hd : (w072645 γ τ).det ≠ 0 :=
    (w301784 g γ hγ τ hτ).1.ne_zero
  have w767044 : h ≠ 0 := by
    rintro rfl
    exact hd (by rw [← hh]; ring)
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr w767044
  have hnd : ‖(w072645 γ τ).det‖ = ‖h‖ ^ 2 := by rw [← hh, norm_pow]
  have hY : 0 ≤ (τ.map Complex.im).det := hτ.2.det_pos.le
  have w462571 : ((‖h‖ ^ 2) ^ 2) ^ ((k : ℝ) / 4) = ‖h‖ ^ k := by
    rw [← pow_mul, ← Real.rpow_natCast (‖h‖) (2 * 2), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast (‖h‖) k]
    congr 1
    push_cast
    ring
  rw [hI g γ hγ τ hτ, hnd, hxy, norm_mul, norm_pow, Real.div_rpow hY (by positivity), w462571]
  field_simp

private theorem w737486 (w171548 : w805679) (w807069 : w701302)
    (w301784 : w826121) (hI : w998009) (hR : w676422)
    (hMax : w259800)
    (w876472 : w134155) (w604275 : w252147) {g M L : ℕ} (hM2 : 2 ∣ M)
    (w646646 : 0 < M) (w262360 : 0 < L) {ρ' : ℝ} (w532567 : w478860 g M L ρ') :
    ∃ ρ, w853167 (g + 1) M L ρ := by
  obtain ⟨w528699, hs⟩ := w604275 g M L hM2 w646646 w262360 ρ' w532567
  obtain ⟨c, hc, w418967⟩ := hR (g + 1)
  obtain ⟨ρ₀, h₀⟩ := w876472 (g + 1) L c w262360 hc
  refine ⟨max w528699 ρ₀, fun k G hk hG w354342 τ hτ => ?_⟩
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w611795 : ∀ (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M)
      (ζ : w935068 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      w751571 (g + 1) L (w528699 * k) (fun τ => aeval (w923273 σ ζ τ) G) :=
    fun σ ζ hζ => w216680
      (mul_le_mul_of_nonneg_right (le_max_left _ _) w532320) (w354342 σ ζ hζ)
  have := w402707 (g := g + 1) w646646
  let j₀ : w709563 (g + 1) M := ⟨(Equiv.refl _, fun _ => 1), fun _ => one_pow _⟩
  have : Nonempty (w709563 (g + 1) M) := ⟨j₀⟩
  let F : w709563 (g + 1) M → Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ :=
    fun i τ => aeval (w923273 i.1.1 i.1.2 τ) G
  obtain ⟨i, τ₀, w242663, w295599, hmax⟩ := hMax (g + 1) c ((k : ℝ) / 4) (w709563 (g + 1) M) F hc
    (by positivity) w418967 (fun i => w807069 _ _ _ _ _)
    (fun γ hγ i => by
      obtain ⟨σ', ζ', hζ', hT⟩ := w171548 (g + 1) M hM2 w646646 γ hγ i.1.1 i.1.2 i.2
      refine ⟨⟨(σ', ζ'), hζ'⟩, fun τ hτ => ?_⟩
      obtain ⟨h, hh, hG'⟩ := hT τ hτ
      exact w509389 w301784 hI hγ hτ hh (hG' k G hG))
    (fun ε hε => by
      obtain ⟨R, hR'⟩ := hs c hc k G hk hG w611795 ε hε
      exact ⟨R, fun i τ hτ w904046 w536646 => hR' i.1.1 i.1.2 i.2 τ hτ w904046 w536646⟩)
  have w579418 : F i τ₀ = 0 :=
    h₀ k (F i) τ₀ hk (w216680
      (mul_le_mul_of_nonneg_right (le_max_right _ _) w532320) (w354342 i.1.1 i.1.2 i.2)) w242663 w295599
      (fun τ hτ => hmax i τ hτ)
  have hle := hmax j₀ τ hτ
  rw [w579418, norm_zero, zero_mul] at hle
  have hpos : 0 < (τ.map Complex.im).det ^ ((k : ℝ) / 4) :=
    Real.rpow_pos_of_pos hτ.2.det_pos _
  have hn : ‖F j₀ τ‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (F j₀ τ)]) (norm_nonneg _)
  have w573381 := norm_eq_zero.mp hn
  simpa [F, j₀, w181329] using w573381

theorem w405679 : w269237 := by
  intro w171548 w807069 w301784 hI hR hMax w876472 w604275 g M hM2 w646646 L w262360
  have key : ∀ g : ℕ, ∃ ρ, w853167 g M L ρ := by
    intro g
    induction g with
    | zero => exact ⟨1, w896963⟩
    | succ g ih =>
      obtain ⟨ρ', h'⟩ := ih
      exact w737486 w171548 w807069 w301784 hI hR hMax w876472 w604275 hM2 w646646 w262360
        (w391341 h')
  obtain ⟨ρ, hρ⟩ := key g
  exact ⟨ρ, fun k G hk hG w354342 => hρ k G hk hG w354342⟩

end w439130.w611278
