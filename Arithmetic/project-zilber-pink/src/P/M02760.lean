module
public import P.M99757

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology w044864

private theorem w550938 {g : ℕ} :
    {τ : Matrix (Fin g) (Fin g) ℂ | w137641 τ} ⊆ w069772 g := by
  intro τ hτ
  have hT : τᵀ = τ := hτ.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hT, Matrix.map_add _ Complex.add_im]
  exact hτ.2.add hτ.2

private theorem w733142 (g : ℕ) :
    w137641 (Matrix.diagonal fun _ : Fin g => Complex.I) := by
  refine ⟨Matrix.isSymm_diagonal _, ?_⟩
  rw [Matrix.diagonal_map (by simp)]
  convert (Matrix.PosDef.one : (1 : Matrix (Fin g) (Fin g) ℝ).PosDef) using 1
  simp [Matrix.diagonal_one]

variable {g : ℕ} {σ : Type}

private theorem w839959 (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) (τ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ}) :
    aeval (R := ℚ) (fun s (τ' : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ}) => F s τ'.1) P τ =
      aeval (fun s => F s τ.1) P := by
  change (Pi.evalAlgHom ℚ (fun _ => ℂ) τ) (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem w944645 (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) :
    P ∈ w235675 F ↔ ∀ τ, w137641 τ → aeval (fun s => F s τ) P = 0 := by
  unfold w235675
  rw [RingHom.mem_ker]
  constructor
  · intro h τ hτ
    have := congrFun h ⟨τ, hτ⟩
    rwa [w839959] at this
  · intro h
    funext τ
    rw [w839959]
    exact h τ.1 τ.2

private theorem w928425 (w394933 : w994056)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, w296404 (F s) ∧ ContinuousOn (F s) (w069772 g))
    (P : MvPolynomial σ ℚ) :
    w296404 (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (w069772 g) := by
  simpa only [aeval_map_algebraMap] using w394933 g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)

private theorem w027879 (w394933 : w994056)
    (hSI : w095048) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, w296404 (F s) ∧ ContinuousOn (F s) (w069772 g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (w242663 : w137641 τ₀)
    (h : ∀ᶠ τ in 𝓝[{τ | w137641 τ}] τ₀, aeval (fun s => F s τ) P = 0) :
    P ∈ w235675 F :=
  (w944645 F P).2 (hSI g _ (w928425 w394933 hF P).1 τ₀ w242663 h)

private theorem w877253 (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    {P : MvPolynomial σ ℚ} (hP : P ∉ w235675 F) :
    ∃ τ, w137641 τ ∧ aeval (fun s => F s τ) P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP ((w944645 F P).2 h)

private theorem w248564 (w394933 : w994056)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, w296404 (F s) ∧ ContinuousOn (F s) (w069772 g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (w242663 : w137641 τ₀)
    (h : aeval (fun s => F s τ₀) P ≠ 0) :
    ∀ᶠ τ in 𝓝[{τ | w137641 τ}] τ₀, aeval (fun s => F s τ) P ≠ 0 :=
  Filter.Tendsto.eventually_ne
    (((w928425 w394933 hF P).2.mono w550938) τ₀ w242663) h

private theorem w401413 (w394933 : w994056)
    (hSI : w095048) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, w296404 (F s) ∧ ContinuousOn (F s) (w069772 g)) :
    (w235675 F).IsPrime := by
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ ℚ) ∈ w235675 F := htop ▸ Submodule.mem_top
    have := (w944645 F 1).1 h1 _ (w733142 g)
    simp at this
  · by_contra hcon
    push Not at hcon
    obtain ⟨hP, hQ⟩ := hcon
    obtain ⟨τ₀, w242663, w686030⟩ := w877253 F hQ
    refine hP (w027879 w394933 hSI hF P w242663 ?_)
    filter_upwards [w248564 w394933 hF Q w242663 w686030, self_mem_nhdsWithin] with τ hτ w438600
    have := (w944645 F (P * Q)).1 hPQ τ w438600
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hτ

private theorem w962170 (w394933 : w994056)
    (hSI : w095048) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, w296404 (F s) ∧ ContinuousOn (F s) (w069772 g))
    (Q : MvPolynomial σ ℚ) (hQ : Q ∉ w235675 F) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : w137641 τ) :
    τ ∈ closure {τ' | w137641 τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := by
  by_contra w005232
  rw [mem_closure_iff_nhds] at w005232
  push Not at w005232
  obtain ⟨t, ht, hempty⟩ := w005232
  refine hQ (w027879 w394933 hSI hF Q hτ ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with τ' h1 h2
  by_contra h3
  have : τ' ∈ t ∩ {τ' | w137641 τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := ⟨h1, h2, h3⟩
  rw [hempty] at this
  exact this

private theorem w945346 [Finite σ] (w117582 : w276099)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, w296404 (F s) ∧ ContinuousOn (F s) (w069772 g))
    (hprime : (w235675 F).IsPrime) (P Q : MvPolynomial σ ℚ)
    (hQ : Q ∉ w235675 F)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ w235675 F)
      (algebraMap (MvPolynomial σ ℚ ⧸ w235675 F)
          (FractionRing (MvPolynomial σ ℚ ⧸ w235675 F))
          (Ideal.Quotient.mk _ P) /
        algebraMap (MvPolynomial σ ℚ ⧸ w235675 F)
          (FractionRing (MvPolynomial σ ℚ ⧸ w235675 F))
          (Ideal.Quotient.mk _ Q))) :
    ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | w137641 τ} ∧ ∀ τ, w137641 τ →
      aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P := by
  have := hprime
  set I := w235675 F
  set K := FractionRing (MvPolynomial σ ℚ ⧸ I)
  set φ : MvPolynomial σ ℚ →+* K :=
    (algebraMap (MvPolynomial σ ℚ ⧸ I) K).comp (Ideal.Quotient.mk I) with hφ
  obtain ⟨p, w527694, hp⟩ := hint
  obtain ⟨p₀, hp₀⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  obtain ⟨w066048, w428092, -, w295639⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts p |>.2 ⟨p₀, hp₀⟩) w527694
  have hpL : w066048.eval₂ φ (φ P / φ Q) = 0 := by
    rw [← w428092, Polynomial.eval₂_map] at hp
    exact hp
  have w441061 : ∀ R, φ R = 0 → R ∈ I := fun R hR => by
    rw [hφ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff] at hR
    exact Ideal.Quotient.eq_zero_iff_mem.1 hR
  have w375737 : φ Q ≠ 0 := fun h => hQ (w441061 Q h)
  have hrel : (w066048.scaleRoots Q).eval P ∈ I := by
    apply w441061
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (φ P) w375737, Polynomial.scaleRoots_eval₂_mul,
      hpL, mul_zero]
  have w432456 : ∀ τ, w137641 τ → aeval (fun s => F s τ) Q ≠ 0 →
      w066048.eval₂ (aeval (fun s => F s τ)).toRingHom
        (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0 := by
    intro τ hτ w165650
    set ψ : MvPolynomial σ ℚ →+* ℂ := (aeval (fun s => F s τ)).toRingHom with hψ
    have h0 : ψ ((w066048.scaleRoots Q).eval P) = 0 := (w944645 F _).1 hrel τ hτ
    have w552804 : ψ Q ≠ 0 := w165650
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (ψ P) w552804,
      Polynomial.scaleRoots_eval₂_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ w552804)
  obtain ⟨τ₀, w242663, w686030⟩ := w877253 F hQ
  obtain ⟨v, w573381, w734758⟩ := w117582 g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)
    (MvPolynomial.map (algebraMap ℚ ℂ) Q) (w066048.map (MvPolynomial.map (algebraMap ℚ ℂ)))
    (w295639.map _) ⟨τ₀, w242663, by rwa [aeval_map_algebraMap]⟩ (fun τ hτ w165650 => by
      rw [aeval_map_algebraMap] at w165650
      rw [Polynomial.map_map, Polynomial.eval_map, aeval_map_algebraMap, aeval_map_algebraMap]
      convert w432456 τ hτ w165650 using 2
      ext <;> simp)
  refine ⟨v, w573381, fun τ hτ => ?_⟩
  simpa only [aeval_map_algebraMap] using w734758 τ hτ

private theorem w244949 {α R : Type} [CommSemiring R]
    (w : α → ℕ) (m : ℕ) (d : α →₀ ℕ) (c : R) :
    weightedHomogeneousComponent w m (monomial d c) =
      if Finsupp.weight w d = m then monomial d c else 0 := by
  classical
  ext d'
  rw [coeff_weightedHomogeneousComponent, apply_ite (fun p : MvPolynomial α R => p.coeff d')]
  by_cases hd : d = d' <;> split_ifs <;> simp_all [coeff_monomial]

private theorem w509001 {α β : Type} (ρ : α → β) (w : β → ℕ) (d : α →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain ρ d) = Finsupp.weight (w ∘ ρ) d := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index] <;> simp [add_mul]

private theorem w962010 {α β : Type} (ρ : α → β) (w : α → ℕ)
    (w' : β → ℕ) (hw : ∀ a, w' (ρ a) = w a) (m : ℕ) (P : MvPolynomial α ℚ) :
    rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) (weightedHomogeneousComponent w m P)) =
      weightedHomogeneousComponent w' m (rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) P)) := by
  have hw' : w' ∘ ρ = w := funext hw
  refine MvPolynomial.induction_on' P (fun d c => ?_) (fun p q hp hq => ?_)
  · by_cases h : Finsupp.weight w d = m
    · simp [w244949, h, w509001, hw', rename_monomial,
        map_monomial]
    · simp [w244949, h, w509001, hw', rename_monomial,
        map_monomial]
  · simp only [map_add, hp, hq]

variable {M : ℕ}

private theorem w247666 (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : w935068 g M ⊕ (Frame g M ⊕ Empty)) :
    w167748 M τ (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      w317447 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem w500420 (s : w935068 g M ⊕ (Frame g M ⊕ Empty)) :
    w098135 g M (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      w207365 g M (Empty.elim : Empty → ℕ) s := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem v988752 (w328628 : w014670) (hg : 1 ≤ g)
    (h2 : 2 ∣ M) (hM : 0 < M) (P : MvPolynomial (w935068 g M ⊕ (Frame g M ⊕ Empty)) ℚ)
    (hP : P ∈ w044864.w798904 M
      (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ)) (m : ℕ) :
    weightedHomogeneousComponent (w207365 g M (Empty.elim : Empty → ℕ)) m P ∈
      w044864.w798904 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  have w107972 : ∀ τ (G : MvPolynomial (w935068 g M ⊕ (Frame g M ⊕ Empty)) ℚ),
      aeval (w167748 M τ) (rename (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim))
          (MvPolynomial.map (algebraMap ℚ ℂ) G)) =
        aeval (fun s => w317447 M
          (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ) G := by
    intro τ G
    rw [aeval_rename, aeval_map_algebraMap,
      show w167748 M τ ∘ Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) = _ from
        funext (w247666 τ)]
  have hP' := (w944645 _ P).1 hP
  refine (w944645 _ _).2 fun τ hτ => ?_
  rw [← w107972, w962010 _ _ _ w500420]
  exact w328628 g M hg h2 hM _ (fun τ' hτ' => by rw [w107972]; exact hP' τ' hτ') m τ hτ

private theorem w303239 (w967377 : w895087)
    (s : w935068 g M ⊕ (Frame g M ⊕ Empty)) :
    w296404 (w317447 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s) ∧
      ContinuousOn (w317447 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s)
        (w069772 g) := by
  rcases s with c | f | e
  · exact (w967377 g M).1 c
  · exact (w967377 g M).2 f
  · exact e.elim

private theorem w176835 {f : Frame g M}
    {q : Polynomial (MvPolynomial (w935068 g M) ℚ)}
    (hq : ∀ τ, w137641 τ →
      (q.map (aeval (R := ℚ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) = 0) :
    q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr (Sum.inl f))) ∈
      w044864.w798904 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  refine (w944645 _ _).2 fun τ hτ => ?_
  have h := hq τ hτ
  rw [Polynomial.eval_map] at h
  change (aeval (fun s => w317447 M
    (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ)).toRingHom _ = 0
  rw [Polynomial.hom_eval₂]
  convert h using 2
  · ext <;> simp [w317447]
  · simp [w317447]

public theorem w928148 : w741858 := by
  intro w733848 w328628 hSI w967377 w394933 w117582 g hg
  obtain ⟨M₀, w140021, w152772⟩ := w733848 g hg
  refine ⟨M₀ * 2, by positivity, fun M hM hdvd => ?_⟩
  have w252441 : M₀ ∣ M := dvd_of_mul_right_dvd hdvd
  have w990244 : 2 ∣ M := dvd_of_mul_left_dvd hdvd
  have hF := w303239 (g := g) (M := M) w967377
  have hprime := w401413 w394933 hSI hF
  refine ⟨hprime, fun P hP m => v988752 w328628 (by omega) w990244 hM P hP m,
    ?_, fun s => (hF s).2.mono w550938,
    fun Q hQ τ hτ => w962170 w394933 hSI hF Q hQ τ hτ,
    fun P Q hQ hint => w945346 w117582 hF hprime P Q hQ hint⟩
  rintro (f | e)
  · obtain ⟨q, hqm, -, hq⟩ := w152772 M hM w252441 f
    exact ⟨q, hqm, w176835 hq⟩
  · exact e.elim

end w439130.w611278
