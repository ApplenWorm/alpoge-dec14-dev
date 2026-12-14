import P.M81994
import P.M10476
import P.M51106
import P.M43661
import P.M50068
import P.M11610

set_option autoImplicit false
noncomputable section
namespace w175273.v074069
open Matrix Complex w581521 Set
open w810138 (v460876 w300491 w467740)
open w228282 (w982834)

theorem w342190 (g r : ℕ) : I • (1 : w300491 (g + r)) ∈ w982834 g r := by
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : w300491 (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r) = I • (1 : w300491 g) from
    Matrix.ext fun i j => by simp [one_apply, (Fin.castAdd_injective g r).eq_iff]]
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : w300491 g)).map im = 1 from Matrix.ext fun i j => by by_cases h : i = j <;> simp [one_apply, h]]
  exact PosDef.one

theorem w922289 (a : w481439) {n g r : ℕ} {𝔲 : w228282.Sub r} {D : w194980 n} {ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ} (p : w497977 𝔲 D ρ)
    {T : w300491 (g + r)} (h : T ∈ w982834 g r) : ∃ μ, w588642 ρ T μ := by
  obtain ⟨𝔭, q, s⟩ := (a.l.w556812 g r).2.1
  obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (v857391 ρ ℂ))).2 (by
    rintro _ ⟨A, m, rfl⟩
    obtain ⟨x, rfl⟩ := (p.w370625 A).1 ((q A).1 m)
    exact ⟨_, w733156.w317487 ρ x⟩) (s T h).1.2.2
  exact ⟨(2 * I)⁻¹ • x, h, by rw [map_smul, smul_inv_smul₀ (by simp), e]⟩

theorem w422254 {n : ℕ} (D : w194980 n) (Γ : Subgroup (w473129 n)) (μ : w295602 n ℂ) : Eqv D Γ μ μ :=
  ⟨1, one_mem _, 0, zero_mem _, by
    rw [L.w611040, add_zero, mul_one, show (1 : w473129 n).1.map (Int.cast : ℤ → ℂ) = 1 from L.w533388, one_mulVec]⟩

theorem w622782 (a : w481439) (w996675 : w604155) (w910061 : w748115) (pt : w188430) (w365333 : w837616) (fr : w846000) (c1 : v739701) (c2 : w171972) (w228561 : w588512) (w603763 : w594480) :
    w930257 := fun g => by
  obtain ⟨M₀, M0, go⟩ := a.b.w043067 g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 => ?_⟩
  obtain ⟨c, 𝒯, go⟩ := go M m0 m1
  have w841755 := a.b.w860498 g r M c 𝒯 go
  obtain ⟨n, D, ρ, p⟩ := w996675 g r 𝔲 𝒟.symm
  choose! ε hε using fun T => w922289 a p (T := T)
  have u1 : ∀ {T μ}, w588642 ρ T μ → ε T = μ := fun h => (w910061 n g r 𝔲 D ρ p ℂ).1
    (smul_right_injective _ (show 2 * I ≠ 0 by simp) ((hε _ h.1).2.symm.trans h.2))
  have w780697 : ∀ {T T' μ}, w588642 ρ T μ → w588642 ρ T' μ → T = T' := fun h h' =>
    w228282.w129794.w399674 (a.l.w751528 g r _ h.1).1 (a.l.w751528 g r _ h'.1).1 (h.2.trans h'.2.symm)
  have h₀ := hε _ (w342190 g r)
  generalize ε (I • 1) = μ₀ at h₀
  obtain ⟨p0, p1⟩ := pt n g r 𝔲 D ρ _ _ p h₀
  obtain ⟨Γ, ar, im⟩ := w365333 n g r 𝔲 D ρ _ _ p h₀ (w228282.w457624 g r M) (fun β h => ((w841755.mem β).1 h).1)
    (w841755.fin.imp fun G h β b => (h β b).2)
  replace c1 := c1 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace c2 := c2 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im 𝒟
  obtain ⟨e1, e2⟩ := w228561 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace w603763 := (w603763 n D μ₀ p0 Γ ar).1
  have w457948 : ∀ T ∈ w982834 g r, ε T ∈ v202846 D μ₀ := fun T h => (p1 _).2 ⟨T, hε T h⟩
  have w842588 : InjOn ε (w982834 g r) := fun T h T' h' e => w780697 (hε T h) (e ▸ hε T' h')
  have w583643 : ∀ S ⊆ w982834 g r, ε '' S = {μ | ∃ T ∈ S, w588642 ρ T μ} := fun S s => Set.ext fun μ =>
    ⟨fun ⟨T, t, e⟩ => ⟨T, t, e ▸ hε T (s t)⟩, fun ⟨T, t, e⟩ => ⟨T, t, u1 e⟩⟩
  have om : ∀ 𝔥 T, w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 𝔥 T) ⊆ w982834 g r := by
    rintro 𝔥 T _ ⟨γ, b, T', t, rfl⟩
    exact w228282.w893910 a.G a.l ((w841755.mem γ).1 b).1 t.1
  refine ⟨n, D, μ₀, Γ, ε, p0, ar, ⟨w457948, w842588, fun μ m => ((p1 μ).1 m).imp fun T t => ⟨t.1, u1 t⟩⟩, (fr n g r 𝔲 D ρ _ _ p h₀).1,
    fun T h T' h' => (e1 T _ _ (hε T h)).trans ⟨fun ⟨T'', t, e⟩ => w780697 e (hε T' h') ▸ t, fun t => ⟨T', t, hε T' h'⟩⟩,
    fun W w => ⟨?_, fun h => ?_⟩, ?_, fun S' s => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    refine (w603763 _).2 ⟨⟨{F ∈ w414667 D μ₀ | ∃ f ∈ 𝒮, ∀ T μ, w588642 ρ T μ → F μ = f T}, fun F h => h.1, Set.ext fun μ => ⟨?_, fun h => ?_⟩⟩,
      Subset.antisymm ?_ fun μ h => ⟨μ, h, w422254 D Γ μ⟩⟩
    · rintro ⟨T, t, rfl⟩
      exact ⟨w457948 T t.1, fun F ⟨_, f, b, e⟩ => (e T _ (hε T t.1)).trans (t.2 f b)⟩
    · obtain ⟨T, t⟩ := (p1 μ).1 h.1
      refine ⟨T, ⟨t.1, fun f b => ?_⟩, u1 t⟩
      obtain ⟨F, k, e⟩ := c2 f (s b)
      exact (e T μ t).symm.trans (h.2 F ⟨k, f, b, e⟩)
    · rintro μ ⟨_, ⟨T, t, rfl⟩, e⟩
      obtain ⟨T', o, t'⟩ := (e1 T _ μ (hε T t.1)).1 e
      exact ⟨T', ⟨t'.1, fun f b => (w228282.v542856.w858241 (s b) ((𝒟.sep T t.1 T' t'.1).2 o)).2 (t.2 f b)⟩, u1 t'⟩
  · have q := (((a.b.w946606 g r M c 𝒯 go 𝔲 𝒟).2.1 ⊤).2.1 W).2
    rw [Subfield.coe_top] at q
    refine q ⟨⟨{f ∈ w810138.F.w357546 (w228282.co M) | ∀ T ∈ W, f T = 0}, fun f b => b.1, Set.ext fun T =>
      ⟨fun t => ⟨w t, fun f b => b.2 T t⟩, fun t => ?_⟩⟩, fun T t T' t' => ?_⟩
    · obtain ⟨𝒮, s, e⟩ := h
      refine (w842588.mem_image_iff w t.1).1 (e.ge ⟨w457948 T t.1, fun F b => ?_⟩)
      obtain ⟨𝒰, k, z⟩ := c1 F (s b)
      obtain ⟨μ, i, j⟩ := z.ge ⟨t.1, fun f o => t.2 f ⟨k o, fun Z y =>
        (z.le ⟨_, hε Z (w y), (e.le ⟨Z, y, rfl⟩).2 F b⟩).2 f o⟩⟩
      exact u1 i ▸ j
    · exact (w842588.mem_image_iff w t'.1).1 (((w603763 _).1 h).2.le ⟨_, ⟨T, t, rfl⟩, (e1 T _ _ (hε T (w t))).2
        ⟨T', ⟨1, one_mem _, T', t', (w228282.v834731 _).symm⟩, hε T' t'.1⟩⟩)
  · rintro _ ⟨𝔥, T, b, k, rfl⟩
    exact ⟨om 𝔥 T, (e2 _).2 ⟨𝔥, T, b, k, w583643 _ (om 𝔥 T)⟩⟩
  · obtain ⟨𝔥, T, b, k, rfl⟩ := (e2 S').1 s
    exact ⟨_, ⟨𝔥, T, b, k, rfl⟩, w583643 _ (om 𝔥 T)⟩

theorem w369022 (d : w930257) (H : w789668) : w228282.w668875 w228282.v783589 := fun g => by
  obtain ⟨M₀, M0, d⟩ := d g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 V v _ => ?_⟩
  obtain ⟨n, D, μ₀, Γ, ε, p, ar, b, -, -, c, s1, s2⟩ := d M m0 m1 r 𝔲 𝒟
  have k : ∀ W ⊆ w982834 g r, W = w982834 g r ∩ ε ⁻¹' (ε '' W) := fun W w =>
    ((inter_comm _ _).trans (b.injOn.preimage_image_inter w)).symm
  refine (C.w248306 (𝓕 := 𝒟.w357546) (S := 𝒟.w060384) (R := fun p q => q ∈ w982834 g r ∧ Eqv D Γ (ε p) (ε q)) b.image_eq
    (fun W w => (c _ inter_subset_left).2 ?_) (fun W w => ?_) (fun W => ⟨fun w => ⟨_, (s1 W w).2, k W (s1 W w).1⟩, ?_⟩)
    (fun _ _ _ => Iff.rfl) (H n D μ₀ Γ p ar)).2.1 V v
  · rwa [image_inter_preimage, b.image_eq, inter_eq_right.2 (w.elim fun T t => t.2.le.trans (sep_subset _ _))]
  · have u : W ⊆ w982834 g r := w.elim fun T t => t.2.le.trans (sep_subset _ _)
    exact ⟨_, (c W u).1 w, k W u⟩
  · rintro ⟨W', w, rfl⟩
    obtain ⟨S, u, rfl⟩ := s2 W' w
    exact k S (s1 S u).1 ▸ u

theorem w666720 (w685956 : w228282.w479949) (w109273 : w228282.v542856.w254435) (d : w930257) : w079308 := fun H => ⟨w685956 (w369022 d H), w109273 (w369022 d H)⟩
end w175273.v074069
