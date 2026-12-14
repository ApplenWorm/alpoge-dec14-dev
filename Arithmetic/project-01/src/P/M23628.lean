import P.M18148
import P.M15953
import P.M55107
import P.M31788
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology w341306 MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace w675311
open w476904

theorem w953426 : v119115 → w605869 → w742713 → w112353 → w727392 → w969428 → v084879 := by
  intro _ w302158 sl dp co w072722 E _ _ p m A τ δ₀ δ y hb hr hδ σ J J' _ _ u u' θ ϑ ν G G' P B c S w236842
  classical
  have gp := w341306.w776185.w629377
  have sh : ∀ U Φ, w166675 τ U Φ → v372544 U (fun w => w910061 (Φ w : A →+* ℂ) G) (fun w => w910061 (Φ w : A →+* ℂ) G')
      (fun w => P.w910061 (Φ w : A →+* ℂ)) ∧ ∀ w ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ),
      v858917 ϑ (fun w => w910061 (Φ w : A →+* ℂ) G') (fun w => P.w910061 (Φ w : A →+* ℂ)) w v = w737743 ϑ δ G' P (Φ w) v := fun U Φ h =>
    (w793227 co S h.1 h.2.1).imp_right fun e w m j v => e δ w j v v fun i x =>
      (sl ℂ E p _ A τ δ₀ δ y hb hr hδ U Φ h).1 w m x (v i)
  have ex : ∃ j, ∀ (φ : A →ₐ[ℂ] ℂ) (v : Fin (j + 1) → Fin p → ℂ), w737743 ϑ δ G' P φ v = 0 := ⟨σ.r * σ.n, fun φ v => by
    obtain ⟨B', c', w971503, h⟩ := w302158 ℂ E p _ A τ δ₀ δ y hb hr hδ
    have w588463 : 1 ≤ 1 + ‖fun i => φ (y i)‖ := le_add_of_nonneg_right (norm_nonneg _)
    obtain ⟨Φ, h1, h2, -⟩ := h φ _ w588463 fun i => (norm_le_pi_norm (fun i => φ (y i)) i).trans (le_add_of_nonneg_left zero_le_one)
    have m := Metric.mem_ball_self (x := fun i => φ (τ i)) (ε := (B' * (1 + ‖fun i => φ (y i)‖) ^ c')⁻¹) (by positivity)
    have e := (sh _ Φ h1).2 _ m _ v
    rw [h2] at e
    exact e.symm.trans (S.iter.nil p _ _ _ _ (sh _ Φ h1).1 _ m v)⟩
  obtain ⟨j, last, nz⟩ : ∃ j, (∀ (φ : A →ₐ[ℂ] ℂ) (v : Fin (j + 1) → Fin p → ℂ), w737743 ϑ δ G' P φ v = 0) ∧
      ¬ ∀ (φ : A →ₐ[ℂ] ℂ) (v : Fin j → Fin p → ℂ), w737743 ϑ δ G' P φ v = 0 := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    have h2 := fun r => Nat.find_min ex (m := r)
    generalize Nat.find ex = r at h2
    rcases r with _ | r
    · obtain ⟨φ, -⟩ := (dp ℂ E p _ A τ δ₀ δ y hb hr hδ 1 one_ne_zero).1
      exact fun h => w476904.v164908 co S δ φ (h φ _)
    · exact h2 r r.lt_succ_self
  obtain ⟨x, hx⟩ : ∃ x : (A →ₐ[ℂ] ℂ) → (Fin j → Fin p) → w807669, ∀ φ I, x φ I = w737743 ϑ δ G' P φ fun i => Pi.single (I i) 1 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨ρ, I₀, w873201, ⟨φ₀, l₀⟩, sp⟩ := v301926 x (by
    by_contra! h
    refine nz fun φ v => ?_
    rw [← w031158, w476904.v891008]
    exact Finset.sum_eq_zero fun I _ => by rw [w031158, ← hx, h, smul_zero])
  obtain ⟨W, hW⟩ : ∃ W : (A →ₐ[ℂ] ℂ) → ℝ, ∀ φ, W φ = w923969 fun a => x φ (I₀ a) := ⟨_, fun _ => rfl⟩
  have w382967 : ∀ φ I, ∃ c : Fin ρ → ℂ, 0 < W φ → ∑ a, c a • x φ (I₀ a) = x φ I := fun φ I => by
    by_cases h : 0 < W φ
    · exact (sp φ ((gp _ _ _).1.1 (hW φ ▸ h)) I).imp fun _ h _ => h
    · exact ⟨0, fun h' => (h h').elim⟩
  choose C hC using w382967
  have w492572 : ∀ φ, 0 ≤ W φ := fun φ => hW φ ▸ (gp _ _ _).2.1
  have key := fun K : Fin ρ × Fin j → Fin p => w072722 E p _ A τ δ₀ δ y hb hr hδ W
    (fun φ => (Matrix.of fun a => C φ fun i => K (a, i)).det) (2 * (B ^ (j + 1)) ^ (2 * ρ)) (c * (j + 1) * (2 * ρ))
    ⟨φ₀, hW φ₀ ▸ (gp _ _ _).1.2 l₀⟩ (fun φ R w588463 hR => ⟨w492572 φ, by
      have b : ∀ I : Fin ρ → Fin j → Fin p, w923969 (fun a => x φ (I a)) ≤ (B ^ (j + 1)) ^ (2 * ρ) * R ^ (c * (j + 1) * (2 * ρ)) :=
        fun I => (gp _ _ _).2.2.1.trans ((Finset.prod_le_prod₀ (fun a _ => sq_nonneg _) fun a _ => pow_le_pow_left₀
          (norm_nonneg _) ((congrArg norm (hx φ (I a))).trans_le (w236842 φ R j (I a) w588463 hR)) 2).trans_eq (by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring))
      have w277002 := b I₀
      rw [← hW] at w277002
      rcases (w492572 φ).eq_or_lt with z | z
      · rw [← z] at w277002 ⊢
        rw [mul_zero, mul_assoc]
        positivity
      · have w747348 := b fun a i => K (a, i)
        have e := (gp _ _ fun a => x φ (I₀ a)).2.2.2.1 (Matrix.of fun a => C φ fun i => K (a, i))
        simp only [of_apply, hC φ _ z, ← hW] at e
        rw [add_mul, ← e]
        linarith⟩) (fun U Φ hs w m => by
      obtain ⟨w321856, e⟩ := sh U Φ hs
      obtain ⟨n, T, w130284, inj, w499379⟩ := S.iter.w499379 p _ _ _ _ w321856 w m
      choose η w089015 eη using fun I : Fin j → Fin p => w499379 j fun i => Pi.single (I i) 1
      have e1 : ∀ᶠ w' in 𝓝 w, ∀ I, x (Φ w') I = T w' (η I w') := by
        filter_upwards [eventually_all.2 eη, hs.1.mem_nhds m] with w' a b I
        rw [hx, ← e w' b, a]
      have e2 : ∀ᶠ w' in 𝓝 w, w923969 (fun a => T w' (η (I₀ a) w')) = W (Φ w') := e1.mono fun w' a => by
        simp only [hW, a]
      have c1 : ContinuousAt (fun w' => W (Φ w')) w := (v694194 w130284 fun a => (w089015 (I₀ a)).continuousAt).congr e2
      refine ⟨c1, fun z => (w994276 w130284 gp inj (fun a => w089015 (I₀ a)) (e2.self_of_nhds.trans z)).imp fun C h =>
        (h.and e2).mono fun w' a => a.2.ge.trans a.1, fun z => ⟨?_, fun t => ?_⟩⟩
      · refine w513605 w130284 gp inj (fun a => w089015 (I₀ a)) (z.trans_eq e2.self_of_nhds.symm) (fun a => w089015 fun i => K (a, i)) ?_
        filter_upwards [e1, c1.eventually_const_lt z] with w' a b i
        simp only [← a]
        exact hC _ _ b
      · obtain ⟨g, D, a1, a2, a3⟩ := S.iter.last p _ _ _ _ w321856 w m j ρ (fun a i => Pi.single (I₀ a i) 1)
          (fun a v₀ => (e w m _ _).trans (last _ _)) (by simpa only [e w m, ← hx, ← hW] using z) t
        have w694113 : ∀ᶠ s : ℂ in 𝓝 0, w + s • t ∈ U :=
          (by fun_prop : ContinuousAt (fun s : ℂ => w + s • t) 0).eventually_mem (hs.1.mem_nhds (by simpa using m))
        refine ⟨g, D, a1, a2.trans ?_, (a3.and w694113).mono fun s a => a.1.trans_eq ?_⟩
        · simp only [e _ w694113.self_of_nhds, ← hx, ← hW]
        · simp only [e _ a.2, ← hx, ← hW])
  choose f g w586492 hg using key
  have w160708 : ∀ K, ∃ f' : A, (K = Function.uncurry I₀ → f' = ∏ K, g K) ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ (∏ K, g K) ≠ 0 →
      0 < W φ ∧ φ f' = φ (∏ K, g K) * (Matrix.of fun a => C φ fun i => K (a, i)).det := fun K => by
    have n : ∀ φ : A →ₐ[ℂ] ℂ, φ (∏ K, g K) ≠ 0 → φ (g K) ≠ 0 := fun φ h =>
      Finset.prod_ne_zero_iff.1 (map_prod φ g _ ▸ h) K (Finset.mem_univ K)
    by_cases h : K = Function.uncurry I₀
    · refine ⟨_, fun _ => rfl, fun φ h0 => ⟨(hg K φ (n φ h0)).1, ?_⟩⟩
      have z := (hg K φ (n φ h0)).1
      have e : (Matrix.of fun a => C φ fun i => K (a, i)) = 1 := Matrix.ext fun a => by
        refine (Fintype.linearIndependent_iffₛ.1 ((gp _ _ _).1.1 (hW φ ▸ z))) _ _ ((hC φ _ z).trans ?_)
        simp [h, one_apply]
      rw [e, det_one, mul_one]
    · refine ⟨f K * ∏ K' ∈ Finset.univ.erase K, g K', fun h' => (h h').elim, fun φ h0 => ⟨(hg K φ (n φ h0)).1, ?_⟩⟩
      have z := n φ h0
      rw [(hg K φ z).2, ← Finset.mul_prod_erase _ g (Finset.mem_univ K), map_mul, map_mul]
      field_simp
  choose f' h1 h2 using w160708
  refine ⟨j, ρ, fun φ => W φ / ‖φ (∏ K, g K)‖ ^ 2, f', ∏ K, g K, ⟨w873201, Finset.prod_ne_zero_iff.2 fun K _ => w586492 K, _, h1 _ rfl⟩,
    last, fun φ h0 => ?_⟩
  have z := (h2 (Function.uncurry I₀) φ h0).1
  have n : ‖φ (∏ K, g K)‖ ≠ 0 := norm_ne_zero_iff.2 h0
  refine ⟨by positivity, fun v => Eq.trans ?_ (v941934 gp (w222759 ϑ δ G' P φ j) (fun a => x φ (I₀ a)) (C φ)
    (fun I => (hC φ I z).trans (hx φ I)) v).symm⟩
  simp only [w668941, (h2 _ φ h0).2, mul_assoc, ← Finset.mul_sum, norm_mul, ← hW]
  field_simp

end w675311
