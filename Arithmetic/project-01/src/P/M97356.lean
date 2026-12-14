import P.M99734
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module w341306 w341306.w618655 w675311.E w675311.B w675311.C w675311.K.v893965

namespace w675311.L

theorem w246320 : w725441 → w885549 → w356168 → w181619 → w562733 → w217398 → w429736 v505362 → w031295 := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, w353116, hh⟩ ⟨w246440, pb, hb⟩ ⟨r1, ce, w855738, r2⟩ w590779
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.w382273 _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := w590779 (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, w855738.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => w246440 (s₂ σ) + ch (s₂ σ), ad (pb.comp p2) (w353116.comp p2), ?_⟩
  intro σ N n d s M K _ _ G hσ M0 w097175 gt go
  have nN := ((o.w727006 N n K _).2 ((o.w727006 N n K _).1 d 0 0 w097175).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, w983405⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have w797114 := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [w536605, Set.image_insert_eq, map_zero, ← Set.range_comp] at w797114
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have w524794 := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 w097175
  rw [v342601.w729122 o] at w524794
  have pr : (v609327 (gen (w910061 φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := w097175.integral ℂ φ
    rwa [← v342601.w729122 o, ← show P = v609327 _ from Ideal.ext b]
  have ga : w721095 n d (cm σ) e (w910061 φ G) := by
    obtain ⟨w085608, R, _, _, x, g1, g2, w731638, w969539⟩ := gt
    obtain ⟨⟨R', _, _, j, w526082⟩, up⟩ := (o.w689634 N d K R _ G x w085608.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j w731638 w526082
    obtain ⟨z, hz⟩ := v342601.v042171 (w526082.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.w643805 ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.w689634 N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) w524794 (b.2 w969539) e fun l => ?_
    obtain ⟨q, -, u⟩ := w797114.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, w265582, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), w910061 φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.w029661 N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga w797114
  obtain ⟨τ, rfl, w915672⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  exact v342601.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (le_of_eq (by rw [pow_add, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ _ (by omega) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast r1)) l1)
      gt c2 (hh (s₂ σ) k p M _ K y τ (by omega) lp M0 w915672 w983405))

end w675311.L
