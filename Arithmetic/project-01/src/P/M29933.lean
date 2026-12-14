import P.M45289
import P.M54145
import P.M43889
import P.M99478

set_option autoImplicit false
namespace w675311.E
open MvPolynomial NumberField w341306 w341306.w618655

theorem w781654.dim {N n d a b : ℕ} {K : Type} [Field K] {I : Ideal (MvPolynomial (Fin N) K)} (h : w887255 n d a b I) : n + 1 ≤ N := by
  obtain ⟨P, pp, hP, lin⟩ := h.integral K (RingHom.id K)
  obtain ⟨e, γ, -, c⟩ := h.canonical
  let ψ : MvPolynomial (Fin N) K →+* P.ResidueField := algebraMap _ _
  have ker : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => Ideal.algebraMap_residueField_eq_zero
  obtain ⟨w, -, li, -⟩ := c P.ResidueField (ψ.comp C) (fun i => ψ (X i))
    (fun z => pp.ne_top ((Ideal.eq_top_iff_one _).2 ((hP 1).2 fun l => (X_ne_zero l (lin _ ((ker _).1 (congrFun z l)) (isHomogeneous_X K l))).elim))) fun f m => by
      have := Ideal.mem_map_of_mem (map (RingHom.id K)) m
      rw [map_id] at this
      rw [← map_mvPolynomial_eq_eval₂]
      exact (ker f).2 ((hP f).2 fun l => ⟨0, by rwa [pow_zero, one_mul]⟩)
  simpa using li.fintype_card_le_finrank

theorem w737480 : v119115 → w990209 → w565188 → ∀ ok, (∀ b r, Monotone (ok b r)) → w370456 ok → w675044 ok := by
  intro o w802353 ⟨cg, w835748, h₁⟩ ok w097175 ⟨cm, km, h₂⟩
  have B := o.tow566127
  have w733344 := o.w149801
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((w802353.w382273 f g).2 h h').1
  obtain ⟨τ, w212697, hτ⟩ : ∃ τ : ℕ → ℕ, Computable τ ∧ ∀ σ, τ σ = (σ + 1) ^ σ + (σ + σ) :=
    ⟨_, ad ((w802353.w382273 _ _).2 Computable.succ Computable.id).2.2.1 (ad Computable.id Computable.id), fun _ => rfl⟩
  refine ⟨fun σ => cm (τ σ) + cm (τ σ) + (cg (τ σ) + cg (τ σ)) + 4, ad (ad (ad (km.comp w212697) (km.comp w212697)) (ad (w835748.comp w212697) (w835748.comp w212697))) (.const 4),
    fun σ N n d a b K _ _ S I hσ a0 k h ln w779923 => ?_⟩
  obtain ⟨P0, D1, w553964⟩ := w881619.w225675 S
  have w763331 := add_nonneg (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.2 P0))) (Real.log_nonneg D1)
  rw [w341306.w063834.v966035, ← w553964]
  rcases o.w627781 N n d a b K I a0 h ln with z | ⟨s, hs, F, w586492, rfl⟩
  · refine ⟨1, {g | g ∈ I ∧ g.IsHomogeneous d}, by rw [(B.move N K I 1).1]; exact h.cut, fun f hf => ⟨hf.2, fun α => ?_⟩⟩
    obtain rfl : f = 0 := z.le hf.1
    exact Height.logHeight₁_zero.trans_le (mul_nonneg (by positivity) w763331)
  have s1 : _ ≤ (σ + 1) ^ σ := (w732818.v728609 N d).trans ((Nat.pow_le_pow_left (show d + 1 ≤ σ + 1 by omega) N).trans (Nat.pow_le_pow_right σ.succ_pos (show N ≤ σ by omega)))
  have s2 := w781654.dim h
  have w624511 := hτ σ
  have le : s + N + n + d + a + b ≤ τ σ := by omega
  obtain ⟨u, g, t, t0, ht, fl⟩ := h₁ _ s N n d a b K F le a0 w586492 S h w779923
  obtain ⟨g1, e1⟩ := ((w733344 s N n d a b K F).1 w586492).1 g
  obtain ⟨g2, e2⟩ := ((w733344 s N n d a b K _).1 g1).2.1 u
  obtain ⟨g', hg⟩ := h₂ _ s N n d a b K _ le a0 g2 (w097175 _ _ (show σ ≤ τ σ by omega) k) _ (mul_pos t0 P0) fl
  obtain ⟨w731638, w694113⟩ := ((w733344 s N n d a b K _).1 g2).1 g'
  rw [e2, e1, (B.move N K _ g).2.2.1] at w694113
  obtain ⟨e, -, he⟩ := (B.w553143 s N d).1
  refine ⟨g * g', Set.range (w553143 d (w547636 g'.val (C (u : K) * w547636 g.val F))), fun f => by rw [← w694113]; exact Iff.rfl, ?_⟩
  rintro _ ⟨β, rfl⟩
  refine ⟨w731638.nice.1.1 β, fun α => ?_⟩
  have r1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨H, H1, nb, H2⟩ := w619739.v952775 w802353.w848280 (cm (τ σ)) r1 D1 t0 one_pos P0 ht (Nat.cast_one.trans_le (D1.trans (w802353.w848280 _ 0 _ 0 0 _ 0 r1 D1).1))
  rw [mul_one] at nb
  have := ((o.w988942 K _).2.1 _ H1 ⟨(hg (e β α)).1, fun ι => ((hg (e β α)).2 ι).trans nb⟩).trans H2
  rwa [← he] at this
end w675311.E
