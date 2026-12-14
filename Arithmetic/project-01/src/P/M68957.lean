import P.M18148
import P.M57484
import P.M75913
import P.M28195
set_option autoImplicit false

open MvPolynomial w341306
namespace w675311
open w999620 w431496

theorem w431496.v537254 (o : v119115) {N n d a b : ℕ} {A K J : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Fintype J]
    (G : J → v288669 N A) (fa : w128340 n d a b (w910061 (algebraMap A K) G)) (sp : w678714 (gen (w910061 (algebraMap A K) G))) : ∃ w ≠ (0 : A),
      ∀ (L : Type) [Field L] (φ : A →+* L) (O : ValuationSubring L) (z : L), φ w ≠ 0 → (∀ c, φ c ∈ O) → z ∈ O →
        w623087 n a b O (φ w * z) (v609327 (gen (w910061 φ G))) := by
  have inj := IsFractionRing.injective A K
  have hG : ∀ j, (G j).IsHomogeneous d := fun j => IsHomogeneous.of_map inj (fa.1 j)
  have w128421 : ∀ (B C : Type) [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C), w910061 g (w910061 f G) = w910061 (g.comp f) G :=
    fun B C _ _ f g => funext fun j => map_map f g (G j)
  have on : ∀ (L k : Type) [Field L] [Field k] (φ : A →+* L) (χ : L →+* k) (x : Fin N → k),
      w662836 (gen (w910061 φ G)) χ x ↔ x ≠ 0 ∧ ∀ j, eval₂ (χ.comp φ) x (G j) = 0 := fun L k _ _ φ χ x =>
    ((o.gen N L J (w910061 φ G)).1 k χ x).1.trans (and_congr_right' (forall_congr' fun j => (eval₂_map φ x χ (G j)).congr_left))
  obtain ⟨T, f, t⟩ := o.w780749 N n d a b K J _ fa
  obtain ⟨u, u0, A', _, j, e, e1, e2, w694113, w033666⟩ := v807956 A T f
  have w626790 : e.comp j = algebraMap A K := RingHom.ext w694113
  obtain ⟨-, -, w221971, γ, can⟩ := t A' e (w910061 j G) e1 e2 (by rw [w128421, w626790])
  obtain ⟨v, v0, γ₀, hγ⟩ := den e1 w694113 fun q : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ q.1 q.2
  have w828903 : Function.Injective j := fun x y h => inj (by rw [← w694113, ← w694113, h])
  have ho : ∀ q, (γ₀ q).IsHomogeneous (w221971 + a * (n + 1) + b) := fun q => IsHomogeneous.of_map w828903 (by
    rw [hγ]
    exact (can.1 _ _).C_mul _)
  have cn : ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → φ v ≠ 0 → w487496 n a b w221971 (gen (w910061 φ G)) fun l S => map φ (γ₀ (l, S)) := by
    intro L _ φ hu w573381
    obtain ⟨ψ, hψ⟩ := w033666 L φ hu.isUnit
    obtain rfl : φ = ψ.comp j := RingHom.ext fun c => (hψ c).symm
    have c1 := ((o.sat N A' (gen (w910061 j G))).2.2.2.2.2.2 L ψ).2.2.1 n a b w221971 γ can
    rw [← ((o.gen N A' J (w910061 j G)).2.2.2 L ψ).1, w128421] at c1
    refine ⟨fun l S => (ho _).map _, fun k _ χ x x0 hx => ?_⟩
    obtain ⟨w, c, li, s, c0, hc⟩ := c1.2 k χ x x0 hx
    refine ⟨w, χ (ψ (j v)) * c, li, s, mul_ne_zero ((map_ne_zero χ).2 w573381) c0, fun l S => ?_⟩
    have h : eval₂ χ x (map ψ (γ l S)) = _ := hc l S
    show eval₂ χ x (map (ψ.comp j) (γ₀ (l, S))) = _
    rw [← map_map, hγ, map_mul, map_C, eval₂_mul, eval₂_C, h]
    ring
  obtain ⟨u₁, e₁, u1, h1⟩ := o.w721993 N A (J ⊕ Fin N × (Fin a → Fin (n + 1) → Fin N)) K (Sum.elim G γ₀)
    (Sum.elim (fun _ => d) fun _ => w221971 + a * (n + 1) + b) (algebraMap A K) (Sum.forall.2 ⟨hG, ho⟩) fun k _ ψ x hx => by
      have z := ((o.gen N A _ (Sum.elim G γ₀)).1 k _ x).1.1 hx
      have w937026 := (on K k _ ψ x).2 ⟨z.1, fun j => z.2 (.inl j)⟩
      have w067778 := cn K _ ((map_ne_zero_iff _ inj).2 u0) ((map_ne_zero_iff _ inj).2 v0)
      obtain ⟨w, c, li, s, -, -⟩ := w067778.2 k ψ x w937026.1 w937026.2
      obtain ⟨l, S, h⟩ := ((o.w679575 N n a b w221971 K J _ _ fa.2.1 ((((o.gen N K J _).1 k ψ x).2 w937026).2 n w ⟨li, s⟩).1 w067778.1).1 w067778 k ψ x w937026).1
      exact h ((eval₂_map _ x ψ _).trans (z.2 (.inr (l, S))))
  have st := IsScalarTower.algebraMap_eq A K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic A (AlgebraicClosure K) := ⟨fun y => (IsFractionRing.isAlgebraic_iff A K _).2 (Algebra.IsAlgebraic.isAlgebraic y)⟩
  have w399631 : Function.Injective (algebraMap A (AlgebraicClosure K)) := by
    rw [st]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp inj
  obtain ⟨t, t0, ht⟩ := w715738 (Ω := AlgebraicClosure K) (fun k _ _ φ => w176604.ext (fun x y h => w399631 (congrArg Subtype.val h)) φ) hG
    fun l h => sp _ (algebraMap K _) l fun x hx => h x fun j => by
      rw [aeval_def, st]
      exact ((on K _ _ _ x).1 hx).2 j
  refine ⟨u * v * u₁ * t, mul_ne_zero (mul_ne_zero (mul_ne_zero u0 v0) fun h => u1 (by rw [h, map_zero])) t0, fun L _ φ O z h0 hφ hz => ?_⟩
  have w918091 := h0
  simp only [map_mul, mul_ne_zero_iff] at w918091
  have w537118 := fun (k : Type) [Field k] (χ : L →+* k) x => ((o.sat N L (gen (w910061 φ G))).2.2.2.1 k χ x).1.trans (on L k φ χ x)
  refine ⟨⟨w221971, _, ((o.sat N L _).2.2.2.2.2.1 n a b w221971 _).2 (cn L φ w918091.1.1.1 w918091.1.1.2), fun l S α => (coeff_map φ _ α).symm ▸ hφ _,
    fun L' _ χ O' x cm hx w790841 ⟨i, w596062⟩ => ?_⟩, fun l _ li => ?_⟩
  · subst cm
    by_contra! h
    have le : O'.valuation (χ (φ (u * v * u₁ * t) * z)) ≤ O'.valuation (χ.comp φ u₁) :=
      v759039 O' (z := χ (φ (u * v * t) * z)) (by simp only [map_mul, RingHom.comp_apply]; ring) (mul_mem (hφ (u * v * t)) hz :)
    have w575353 : 0 < O'.valuation (χ.comp φ u₁) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero χ).2 w918091.1.2))
    have := small (f := χ.comp φ) (O := O') hφ w790841 (G := Sum.elim G γ₀) w575353 (Sum.forall.2 ⟨fun j => by
      rw [Sum.elim_inl, ((w537118 L' χ x).1 hx).2 j, map_zero]
      exact w575353, fun q => by
      rw [Sum.elim_inr, ← eval₂_map]
      exact (h q.1 q.2).trans_le le⟩) (h1 i)
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow, w596062, one_pow, mul_one] at this
    exact lt_irrefl _ this
  · obtain ⟨L', _, χ, O', x, rfl, x0, hx, w790841, le⟩ := ht L φ O l w918091.2 hφ li
    exact ⟨L', inferInstance, χ, O', x, rfl, (w537118 L' χ x).2 ⟨x0, hx⟩, w790841, (v759039 O' (z := χ (φ (u * v * u₁) * z))
      (by simp only [map_mul]; ring) (mul_mem (hφ (u * v * u₁)) hz :)).trans le⟩

theorem w918852 : v119115 → w197087 := by
  intro o s N n d a b r
  obtain ⟨c, hc⟩ := o.w208809 (w141595 s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → w371974 n d a b (w770926 y) → (∀ α, v489348 H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, w623087 n a b O (D : L) (w001567 d (w770926 y)))
    (fun c c' l L _ _ y h H h1 h2 h3 h4 => (h H h1 h2 h3 h4).imp fun D p => ⟨p.1, p.2.1.trans (mono h2 l l), p.2.2⟩) fun K _ _ x hx => by
      obtain ⟨A₀, _, _, _, _, _, π, w592866, p1, p2⟩ := v929462 x hx
      have ne : ∀ P, π P ≠ 0 → aeval x (map (algebraMap ℤ ℚ) P) ≠ 0 := fun P h => by
        rw [aeval_map_algebraMap, ← p1]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).2 h
      have rel : ∀ (L : Type) [Field L] [NumberField L] (y : w141595 s N d → L), (∀ P : MvPolynomial (w141595 s N d) ℚ, aeval x P = 0 → aeval y P = 0) →
          ∀ P : MvPolynomial (w141595 s N d) ℤ, aeval x P = 0 → aeval y P = 0 := fun L _ _ y h P e =>
        (aeval_map_algebraMap ℚ y P).symm.trans (h _ ((aeval_map_algebraMap ℚ x P).trans e))
      have x0 : ∀ i, algebraMap A₀ K (π (X i)) = x i := fun i => (p1 _).trans (aeval_X _ _)
      by_cases g : w371974 n d a b (w770926 x)
      swap
      · obtain ⟨u, u0, hu⟩ := o.w532098 s N n d a b A₀ K (w770926 fun i : w141595 s N d => π (X i)) ((o.w547636 s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := w592866 u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← w187845 φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← w187845 _ _ x x0]
        exact hu L φ h2 h3
      have w706241 := g.nice
      rw [← w504903 o.w553143 (algebraMap A₀ K) (fun i => π (X i)) x x0] at w706241
      obtain ⟨w, w579066, hw⟩ := v537254 o _ w706241.1 w706241.2.1
      obtain ⟨P, rfl⟩ := w592866 w
      obtain ⟨c, hc⟩ := w236842 P
      obtain ⟨c', hc'⟩ := v952775 c r
      refine ⟨_, c', ne P w579066, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, w971503, w643057, w101995⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [v284890]; exact (hc _ H hH fun i => (h4 i).2 ι).trans w643057
      obtain ⟨D, w109557, ⟨z, w617143, w020316⟩, D1⟩ := w341306.w561525.w225675 hr (int (fun i => (h4 i).1) P) h2 w971503 hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, w109557, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans w971503) r))).trans w101995, fun O => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (o.w927024.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
      have := hw L φ O z ((hφ P).trans_ne h2) (w592866.forall.2 fun Q => by
        rw [hφ]
        exact mem _ (int (fun i => (h4 i).1) Q)) (mem z w617143)
      rw [w504903 o.w553143 φ _ y fun i => (hφ _).trans (aeval_X _ _), hφ, ← w020316] at this
      exact this
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((o.w547636 s N L F).2.2.2.1 d h3.w248965).2.2.2
  have := hc L (fun α : w141595 s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end w675311
