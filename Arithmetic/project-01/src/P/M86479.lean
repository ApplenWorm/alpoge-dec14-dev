import P.M17918
set_option autoImplicit false

namespace w675311.C
open MvPolynomial NumberField w341306 w675311.E w675311.B

theorem v342601.v042171 {k R : Type} [Field k] [Field R] [Algebra k R] {n : ℕ} (h : Algebra.trdeg k R = n) :
    ∃ y : Fin n → R, IsTranscendenceBasis k y := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k R
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans h)
  exact ⟨_, hs.comp_equiv e.symm⟩

theorem v342601.up {N n c c' : ℕ} {B B' : ℝ} {K : Type} [Field K] [NumberField K] {I : Ideal (v288669 N K)} (l : c ≤ c') (l' : B ≤ B') :
    w575156 n c B I → w575156 n c' B' I := fun ⟨L, R, w674330, w399631, w514551, w532452, w760360, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, w674330, w399631, w514551, w532452, w760360, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => (h α).trans l'⟩

theorem v342601.w729122 (o : w725441) {N : ℕ} {K L J : Type} [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → v288669 N K) :
    v609327 ((v609327 (gen G)).map (map φ)) = v609327 (gen (w910061 φ G)) := by
  let _ := φ.toAlgebra
  rw [((o.gen N K J G).2.2.2 L φ).1]
  exact (congrArg v609327 (o.field N K L (gen G)).2.1.symm).trans (o.sat N L _).2.1

theorem w014435 : w725441 → w885549 → w356168 → w276790 → w487413 → w207179 → w217398 → w429736 w954975 → w211366 := by
  rintro o ⟨cm, pm, hm⟩ ir w130284 ⟨E, pE, ch, w353116, hh⟩ ⟨w246440, pb, hb⟩ ⟨r1, ce, w855738, r2⟩ w590779
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.w382273 _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := w590779 (fun σ k => E (σ + k + k))
    (pE.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) Primrec.snd).to_comp)
  obtain ⟨g, w605533, w894435, w553964⟩ := o.w464664 ch w353116
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, w855738.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => w246440 (s₂ σ) * (g (s₂ σ) + 1), ((o.w382273 _ _).2 (pb.comp p2) (ad (w605533.comp p2) (.const 1))).2.1, ?_⟩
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
  obtain ⟨τ, rfl, w915672⟩ := (w130284 _ K ℂ φ _ k p y τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := hh (s₁ σ + k + k) k _ p M K y τ (by omega) M0 w915672 w983405
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine v342601.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((w553964 (s₁ σ + k + k)).trans (w894435 (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))

end w675311.C
