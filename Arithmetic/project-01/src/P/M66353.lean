import P.M45289
import P.M28195
import P.M55238
set_option autoImplicit false

open MvPolynomial NumberField w341306
namespace w675311.E
open w853896 w431496

theorem w853896.v537254 (o : v119115) (fs : w498183) {N n d a b k e' : ℕ} {A K L J : Type} [CommRing A] [Field K] [Field L] [Fintype J] (j : A →+* K) (φ : K →+* L) (inj : Function.Injective j)
    {D : A} (w109557 : D ≠ 0) {G : J → v288669 N A} {γ : w915440 N n a L} {Z : Set L} (nN : n + 1 ≤ N) (hG : ∀ t, (G t).IsHomogeneous d) (w512847 : ∀ t ∈ Z, ∃ x, φ.comp j x = φ.comp j D * t)
    (w249014 : w535378 Z n a b k e' (w910061 (φ.comp j) G) γ) (pc : w390519 Z k (w910061 (φ.comp j) G)) (O : ValuationSubring K) (hO : ∀ c, j c ∈ O) : w623087 n a b O (j D ^ 2) (v609327 (gen (w910061 j G))) := by
  have ii : Function.Injective (φ.comp j) := φ.injective.comp inj
  have d0 : j D ≠ 0 := (map_ne_zero_iff j inj).2 w109557
  have w128421 : w910061 φ (w910061 j G) = w910061 (φ.comp j) G := funext fun t => map_map j φ (G t)
  have w537118 : ∀ (k : Type) [Field k] (χ : K →+* k) (x : Fin N → k), w662836 (v609327 (gen (w910061 j G))) χ x ↔ x ≠ 0 ∧ ∀ t, eval₂ (χ.comp j) x (G t) = 0 := fun k _ χ x =>
    ((o.sat N K (gen (w910061 j G))).2.2.2.1 k χ x).1.trans (((o.gen N K J (w910061 j G)).1 k χ x).1.trans (and_congr_right' (forall_congr' fun t => (eval₂_map j x χ (G t)).congr_left)))
  obtain ⟨-, γ₀, w586492, can⟩ := (fs N n d a b k e' K L J φ Z (w910061 j G) φ.injective (fun t m => by
    obtain ⟨x, h⟩ := w512847 t m
    refine ⟨j x / j D, ?_⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero φ).2 d0), mul_comm]
    exact h) fun t => (hG t).map j).2 γ nN (by rw [w128421]; exact w249014)
  choose γ₁ g1 using fun u : Fin N × (Fin a → Fin (n + 1) → Fin N) => w853896.lift (φ.comp j) fun α => w512847 _ ((w249014.1 u.1 u.2).2.2 α)
  have g2 : ∀ l S, map j (γ₁ (l, S)) = C (j D) * γ₀ l S := fun l S => map_injective φ φ.injective (by
    rw [map_map, g1, map_mul, map_C, w586492]
    rfl)
  have cn : w487496 n a b e' (gen (w910061 j G)) fun l S => map j (γ₁ (l, S)) := by
    refine ⟨fun l S => ?_, fun k _ χ x x0 hx => ?_⟩
    · show (map j (γ₁ (l, S))).IsHomogeneous _
      rw [g2]
      exact (can.1 l S).C_mul _
    obtain ⟨w, c, li, s, c0, hc⟩ := can.2 k χ x x0 hx
    refine ⟨w, χ (j D) * c, li, s, mul_ne_zero ((map_ne_zero χ).2 d0) c0, fun l S => ?_⟩
    show eval₂ χ x (map j (γ₁ (l, S))) = _
    rw [g2, eval₂_mul, eval₂_C, hc]
    ring
  refine ⟨⟨e', _, ((o.sat N K _).2.2.2.2.2.1 n a b e' _).2 cn, fun l S α => (coeff_map j _ α).symm ▸ hO _, fun L' _ χ O' x cm hx w790841 ⟨i, w596062⟩ => ?_⟩, fun l _ ⟨i, li⟩ => ?_⟩
  · subst cm
    by_contra! h
    obtain ⟨m, -, q, hq, e⟩ := (w249014.2 i).2.1
    have w575353 : 0 < O'.valuation (χ (j D ^ 2)) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero χ).2 (pow_ne_zero 2 d0)))
    have mem := w319400 ii D (H := Sum.elim (w910061 (φ.comp j) G) fun u : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ u.1 u.2) (q := q) (H₁ := Sum.elim (fun t => C D * G t) γ₁) (f := X i ^ m)
      (fun t α => w512847 _ ((hq t).2 α)) (Sum.forall.2 ⟨fun t => by
        rw [Sum.elim_inl, Sum.elim_inl, map_mul, map_C]
        rfl, g1⟩) (by
        rw [map_pow, map_X]
        exact e)
    have := small (f := χ.comp j) (O := O') hO w790841 (G := Sum.elim (fun t => C D * G t) γ₁) w575353 (Sum.forall.2 ⟨fun t => by
      rw [Sum.elim_inl, eval₂_mul, ((w537118 L' χ x).1 hx).2 t, mul_zero, map_zero]
      exact w575353, fun u => by
      rw [Sum.elim_inr, ← eval₂_map]
      exact h u.1 u.2⟩) mem
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow O'.valuation (x i), w596062, one_pow, mul_one, RingHom.comp_apply, map_pow j] at this
    exact lt_irrefl _ this
  · obtain ⟨P, P', pp, hP⟩ := pc
    obtain ⟨O', rfl⟩ := up φ O
    have w097175 : ∀ t, v174850 Z k t → φ (j D) * t ∈ O' := fun t ⟨c, hc, e⟩ => v454453 O' (hO D) (fun m => by
      obtain ⟨x, h⟩ := w512847 _ (hc m)
      rw [← show φ (j x) = φ (j D) * c m from h]
      exact hO x) e
    have w702372 : l i ≠ 0 := fun z => by
      rw [z, map_zero] at li
      exact zero_ne_one li
    have u : O'.valuation (φ (l i)) = 1 := le_antisymm ((O'.valuation_le_one_iff _).2 (((O'.comap φ).valuation_le_one_iff _).1 li.le)) (by
      have : φ (l i)⁻¹ ∈ O' := ((O'.comap φ).valuation_le_one_iff _).1 (by rw [map_inv₀, li, inv_one])
      rwa [← O'.valuation_le_one_iff, map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero φ).2 w702372)))] at this)
    obtain ⟨m, x0, le⟩ := row O' ((map_ne_zero φ).2 d0) pp (fun s t => w097175 _ ((hP s).2 t).2) (l := fun s => φ (l s)) u
    refine ⟨L, inferInstance, φ, O', _, rfl, (w537118 L φ _).2 ⟨x0, fun t => ?_⟩, fun s => w097175 _ ((hP m).2 s).1, (congrArg O'.valuation (map_pow φ (j D) 2)).trans_le le⟩
    let _ := (φ.comp j).toAlgebra
    have z : aeval (P m) (G t) = 0 := (eval_map (φ.comp j) (P m) (G t)).symm.trans ((hP m).1 t)
    exact (v563462 (hG t) (φ (j D)) (P m)).trans (by rw [z, mul_zero])

theorem w066173 : v119115 → w990209 → w498183 → w432403 → w216933 := by
  intro o e fs ⟨c, cc, hc⟩
  refine ⟨fun σ => c σ + 2, ((e.w382273 c fun _ => 2).2 cc (Computable.const 2)).1, fun σ s N n d a b K _ _ F l a0 w281695 H h1 hF => ?_⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨D, k, e', G, γ, Z, w109557, w381785, nN, hG, eg, -, w512847, w249014, pc⟩ := hc σ s N n d a b K F l a0 w281695 φ H h1 hF
  refine ⟨D ^ 2, pow_pos w109557 2, ?_, fun O => ?_⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg D) w381785 2).trans (e.w848280 (c σ) 0 _ 0 2 H H Module.finrank_pos h1).2.2.2.2.1
  have q := w853896.v537254 o fs (algebraMap (𝓞 K) K) φ RingOfIntegers.coe_injective (D := D) (Nat.cast_ne_zero.2 w109557.ne') nN hG
    (fun t m => (w512847 t m).imp fun x h => h.trans (by rw [map_natCast])) w249014 pc O fun x => int O x.isIntegral_coe
  rwa [eg, map_natCast, ← Nat.cast_pow] at q
end w675311.E
