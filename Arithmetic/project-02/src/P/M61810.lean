import P.M19701
import P.M56868
import P.M50589
import P.M75838

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

theorem w210322 {F W : Type} [Field F] [AddCommGroup W] [Module F W] {V : ValuationSubring F} {S S' : Set W} {a : F}
    (h : Submodule.span V S = v657442 V a S') (c : F) : v657442 V c S = v657442 V (c * a) S' :=
  le_antisymm (w225901 fun _ hs => w154163 c (fun _ h => w094216 _ h) (h ▸ Submodule.subset_span hs))
    (w225901 fun s hs => mul_smul c a s ▸ w070911 c (fun _ h => w094216 _ h) (h ▸ w094216 a hs))

theorem w465405 {F : Type} [Field F] {V : ValuationSubring F} {a : F} {n : ℕ} (hn : 0 < n) (h : a ^ n ∈ V) :
    a ∈ V := by
  rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le hn.ne', V.valuation_le_one_iff] at h

section

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {ρ N : ℕ} {V : ValuationSubring K} {κ : Fin ρ → Ω}
  {E G G' : Set (w467740 K ρ)} {Λ : Set (K × K)} {p l : w467740 K ρ} {u x z m a θ : K}
  (h : Loc V N κ E G G' Λ p l u (x ^ N) z m) (hN : 0 < N) (hu : u ≠ 0) (hx : x ≠ 0) (ha : a ≠ 0)
include h hN hu hx ha

theorem Loc.low : v657442 V a E ⊔ v657442 V (a / (u * x)) G' = v657442 V a (insert (x⁻¹ • p) E) := by
  have e : ∀ y ∈ v657442 V (u * x ^ N) E, (a / (u * x)) • y ∈ v657442 V a E := fun y =>
    w154163 _ fun s => w807080 ha <| by
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 hN
      convert pow_mem (w465405 hN h.w596062) N using 1
      field_simp
      ring
  have e' : a • x⁻¹ • p = (a / (u * x) * u) • p := by
    rw [smul_smul]
    congr 1
    field_simp
  refine le_antisymm (sup_le (w871686 (Set.subset_insert _ _)) (w225901 fun v w573381 => ?_)) (w225901 ?_)
  · obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub v w573381)
    rw [smul_add]
    refine add_mem (w154163 _ ?_ hy) (w871686 (Set.subset_insert _ _) (e _ hy'))
    rintro _ rfl
    exact e' ▸ w094216 a (Set.mem_insert _ _)
  · rintro _ (rfl | hs)
    · obtain ⟨y, hy, y', hy', e1⟩ := Submodule.mem_sup.1 h.gen
      rw [e', mul_smul, ← e1, smul_add, add_comm]
      exact Submodule.add_mem_sup (e _ hy') (w070911 _ (fun _ => w094216 _) hy)
    · exact Submodule.mem_sup_left (w094216 a hs)

theorem Loc.high (hθ : θ ≠ 0) (h1 : ∀ g ∈ G, g.2 / (u * θ * x ^ N) ∈ V)
    (h2 : ∃ g ∈ G, g.2 ≠ 0 ∧ u * θ * x ^ N / g.2 ∈ V) : v657442 V a (insert (x⁻¹ • p) E) ⊔ v657442 V (a / (u * x ^ N / x)) G =
      v657442 V a (insert ((θ * x) • l) (insert (x⁻¹ • p) E)) := by
  have key : ∀ g ∈ G, (a / (u * x ^ N / x)) • (g - g.2 • l) ∈ v657442 V a (insert (x⁻¹ • p) E) := fun g hg => by
    refine w154163 _ ?_ (h.sec g hg)
    rintro _ (rfl | hs)
    · have : z * x ^ 2 ∈ V := w465405 hN (by convert h.w476996 using 1; ring)
      convert w738408 this (w094216 a (Set.mem_insert (x⁻¹ • p) E)) using 1
      simp only [smul_smul]
      congr 1
      field_simp
    · exact w807080 ha (by convert w465405 hN h.w596062 using 1; field_simp) (Or.inr hs)
  refine le_antisymm (sup_le (w871686 (Set.subset_insert _ _)) (w225901 fun g hg => ?_)) (w225901 ?_)
  · rw [← sub_add_cancel g (g.2 • l), smul_add]
    refine add_mem (w871686 (Set.subset_insert _ _) (key g hg)) ?_
    convert w738408 (h1 g hg) (w094216 a (Set.mem_insert ((θ * x) • l) _)) using 1
    simp only [smul_smul]
    congr 1
    field_simp
  · rintro _ (rfl | hs)
    · obtain ⟨g, hg, w586492, g1⟩ := h2
      convert w738408 g1 (Submodule.add_mem_sup (neg_mem (key g hg)) (w094216 (a / (u * x ^ N / x)) hg)) using 1
      rw [smul_sub, neg_sub, sub_add_cancel]
      simp only [smul_smul]
      congr 1
      field_simp
    · exact Submodule.mem_sup_left (w094216 a hs)

end

open v024315.w618290 w657597 in
theorem w253220 : w145673 := by
  intro o hR hS L Ω K _ _ _ _ _ t x₀ hb hK A A' hA r κ ν P G G' Ψ N D w859874 w418122 Q h w087246 w105579
  have := hK.closed
  have ht : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c e => by
    have := hA.w578634
    rw [sub_eq_zero.1 e, show algebraMap Ω K (algebraMap L Ω c) = w220534 Ω c from rfl, hA.const] at this
    exact zero_ne_one this
  have t0 : t ≠ 0 := by simpa using ht 0
  obtain ⟨r1, r2, w080042, w773159⟩ := hR K
  obtain ⟨k, hk⟩ := o.w265582.w945019 L Ω t hb _ ν ⊤ h.w246212
  obtain ⟨Y, hY⟩ := hk k le_rfl
  obtain ⟨Z, w512847⟩ := h.w422886
  set D₁ := D - w418122 + Q + (k : ℚ) • v892529 K t with w731726
  obtain ⟨H', w837062⟩ := hS K _ (Y.image (up K)) G' D₁ ((k : ℚ) • v892529 K t) (D + -w418122) (by simpa [w731726] using w105579)
    (by convert r2 _ _ w087246 (w080042 k (v892529 K t) (by positivity) (r1 _ _)) using 1; rw [w731726]; abel)
  obtain ⟨R, s1, s2⟩ := w773159 (D + (N : ℚ) • -w418122 - -w418122 - D₁)
  obtain ⟨H, hH⟩ := hS K _ H' G (D₁ + R) D₁ (D + (N : ℚ) • -w418122 - -w418122) (by simpa using s1)
    (by convert s2 using 1; abel)
  have key : ∀ b V, w893729.w165908 b.1 V → ∃ θ x p, ∃ l : w467740 K r, v893965 w859874 V θ ∧ v893965 (-w418122) V x ∧ x ∈ V ∧ ν b p ≤ 1 ∧
      (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ l.2 = 1 ∧
      (∀ a, v893965 D₁ V a → w502884 H' V = v657442 V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
      ∀ a, v893965 (D₁ + R) V a → w502884 H V = v657442 V a (insert ((θ * x) • l) (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
        ∀ g ∈ H, w687699 κ g ∈ v657442 V a (v231836 A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
    intro b V hV
    obtain ⟨u, θ, x, z, m, p, l, w884060, w216018, w507285, hp, hp', top, hl⟩ := h.loc b V hV
    obtain ⟨-, g1, g2, -⟩ := o.gen K V
    obtain ⟨w118552, -, -, w416359⟩ := w005632 o.gen t0 b V ((o.w265582.under L Ω t hb K V).2 b hV) k
    have u0 := w113527 w884060
    have x0 := w113527 w507285
    have xV := w465405 h.pos hl.w596062
    have low : ∀ a, v893965 D₁ V a → w502884 H' V = v657442 V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})) := fun a ga => by
      rw [w837062 V a _ _ ga ((g2 _ _ k).1 w118552) (w829455 w884060 w507285), ← hl.low h.pos u0 x0 (w113527 ga), Finset.coe_image]
      congr 1
      refine le_antisymm (w225901 ?_) (w225901 ?_)
      · rintro _ ⟨q, hq, rfl⟩
        rw [← w738800 t0 b k, div_mul_cancel₀ _ (pow_ne_zero _ w416359)]
        exact w094216 a ⟨_, w573879 h.w246212 b ((hY b).1 q hq).2, rfl⟩
      · rintro _ ⟨e, he, rfl⟩
        obtain ⟨c, hc, e1⟩ := (hY b).2 _ trivial (w824894 h.w246212 b k he)
        rw [show a • up K e = (a / algebraMap Ω K (w618290.v798554 b) ^ k) • up K (w618290.v798554 b ^ k • e) by
          rw [w642625, smul_smul, map_pow, div_mul_cancel₀ _ (pow_ne_zero k w416359)], e1, w794261, Finset.smul_sum]
        exact sum_mem fun q hq => by
          rw [smul_comm]
          exact w738408 (hV _ (hc q)) (w094216 _ (Set.mem_image_of_mem _ hq))
    refine ⟨θ, x, p, l, w216018, w507285, xV, hp, hp', hl.one, low, fun a ga => ?_⟩
    obtain ⟨a', w362906⟩ := w211147 D₁ V
    have a0 := w113527 ga
    have n0 : u * θ * x ^ N ≠ 0 := mul_ne_zero (mul_ne_zero u0 (w113527 w216018)) (pow_ne_zero _ x0)
    have e1 := hH V a a' _ ga w362906 ((g1 _ _ (w829455 w884060 ((g2 _ _ N).1 w507285))).2.2.2 _ _ w507285).2
    rw [w210322 (low a' w362906), div_mul_cancel₀ _ (w113527 w362906)] at e1
    refine ⟨e1.trans (hl.high h.pos u0 x0 a0 (w113527 w216018) (fun g hg => (v759039 V n0).1
      (top ▸ Finset.le_sup (f := fun g : w467740 K r => V.valuation g.2) hg)) ?_), fun g hg => ?_⟩
    · obtain ⟨g, hg, e⟩ := G.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => n0 <| by
        rw [e, Finset.sup_empty, bot_eq_zero] at top
        exact (map_eq_zero _).1 top.symm) fun g => V.valuation g.2
      have w586492 : g.2 ≠ 0 := fun e' => n0 ((map_eq_zero V.valuation).1 (by rw [← top, e, e', map_zero]))
      exact ⟨g, hg, w586492, (v759039 V w586492).1 (top.symm.trans e).le⟩
    have sub : v231836 A A' '' Ψ ⊆ v231836 A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c)) :=
      Set.image_mono (by simp)
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (e1.le (Submodule.subset_span hg))
    rw [← w584171, map_add]
    refine add_mem (w940370 _ ?_ hy) (w940370 _ (fun g hg => w154163 _ (fun s hs => w807080 a0 ?_ (sub hs))
      (hl.log g hg)) hy')
    · rintro _ (rfl | ⟨e, he, rfl⟩)
      · rw [map_smul, smul_smul]
        refine w154163 _ (fun s hs => w807080 a0 (w465405 h.pos ?_) (sub hs)) hl.w503663
        convert hl.mm using 1
        rw [← div_pow]
        congr 1
        field_simp
      · obtain ⟨c, hc, e2⟩ := w512847 b
        have := w421907 hA c (ht c) one_ne_zero 0 κ a0 a e
        rw [← map_smul, w584171, this]
        refine w738408 (by simpa [a0] using hV _ (e2 e he)) ?_
        rw [pow_zero, mul_one]
        exact w094216 a ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc), rfl⟩
    · convert xV using 1
      field_simp
  refine ⟨H, H', D₁ + R, k, ⟨h.w246212, fun b V hV => ?_, h.flat,
    Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c), fun V hV a ga g hg => ?_⟩, fun V hV a a' ga w362906 w => ?_⟩
  · obtain ⟨θ, x, p, l, w216018, w507285, xV, hp, hp', l1, -, e⟩ := key b V hV
    obtain ⟨a, ga⟩ := w211147 (D₁ + R) V
    refine ⟨a, θ, x, ga, w216018, w507285, xV, p, hp, hp', (a * θ * x) • l.1, (e a ga).1.trans ?_⟩
    rw [v657442, Set.image_insert_eq, Set.image_insert_eq, Set.image_image, Set.union_insert, Set.union_singleton,
      Set.insert_comm, smul_smul, smul_smul, div_eq_mul_inv, ← mul_assoc]
    congr 3
    exact Prod.ext rfl (by simp [l1])
  · obtain ⟨b, hV⟩ := (o.w265582.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, -, -, -, -, -, -, -, e⟩ := key b V hV
    have := (e a ga).2 g hg
    rwa [v657442, Set.image_image] at this
  · obtain ⟨b, hV⟩ := (o.w265582.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, w216018, w507285, -, -, -, l1, e', e⟩ := key b V hV
    have z : ∀ y ∈ Submodule.span V (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})), y.2 = 0 := fun y hy =>
      w568194 (LinearMap.snd K _ _) (U := ⊥) (by rintro _ (rfl | ⟨e, -, rfl⟩) <;> simp [up]) hy
    rw [e' a' w362906, (e a ga).1, v657442, v657442, w816080.w690845 (w113527 w362906), w816080.w690845 (w113527 ga),
      inv_smul_smul₀ (w113527 w362906), inv_smul_smul₀ (w113527 ga)]
    refine ⟨fun hw => ⟨z w hw, Submodule.span_mono (Set.subset_insert _ _) hw⟩, fun ⟨h0, hw⟩ => ?_⟩
    obtain ⟨c, y, hy, rfl⟩ := Submodule.mem_span_insert.1 hw
    have : (c : K) = 0 := by simpa [w921474, z y hy, l1, w113527 w216018, w113527 w507285] using h0
    rwa [w921474, this, zero_smul, zero_add]

end w439130.w893729.v024315.w386538
