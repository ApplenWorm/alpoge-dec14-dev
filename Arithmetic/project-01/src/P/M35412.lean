import P.M39739
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185
theorem w970880 : w248145 → ∀ N n d : ℕ, ∃ u u' : ℕ,
    w334738 fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → w056596.v796793 J u u' D.ϑ := by
  intro o N n d
  obtain ⟨B, e, w858269, hB⟩ := o.w286417 n N d
  refine ⟨e, 2, ?_⟩
  rintro σ J J' _ _ D hD rfl rfl rfl
  obtain ⟨C, C0, hC⟩ := o.w638856 σ.n σ.r D.m D.𝒢
  refine ⟨C * B, fun p U G G' P hc G₁ g f₁ w412269 hg y hy j v R ρ w588463 w873201 hR hρ => ?_⟩
  have w669257 : 0 ≤ R := zero_le_one.trans w588463
  rcases w873201.eq_or_lt with rfl | w873201
  · rcases j with _ | j
    · rw [Subsingleton.elim v ![]]
      simp
    · rw [zero_pow (by omega), mul_zero]
      positivity
  have h := fun t ht => hD (G' t) (o.w803503 _ _ _ _ 0 0 J' U G' hc.top t ht)
  have pj : ∀ t ∈ U, v547096 σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht => (h t ht).1
  obtain ⟨X₀, ε₀, -⟩ := o.w803503 _ _ _ _ 0 0 J U G₁ f₁ y hy
  have ex : ∀ t, ∃ (X : w990568 σ.n) (ε : X.M → w427199 σ.N), t ∈ U → v547096 σ.d (G₁ t) X ε := fun t => by
    by_cases ht : t ∈ U
    · exact (o.w803503 _ _ _ _ 0 0 J U G₁ f₁ t ht).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨X₀, ε₀, fun h => (ht h).elim⟩
  choose X ε₁ w536379 using ex
  choose μ hμ using fun i => (o.w864864.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj y hy (v i)).1
  choose ν hν using fun i => (o.w864864.2 _ _ _ _ 0 0 J U G₁ X ε₁ f₁ w536379 y hy (v i)).1
  obtain ⟨b, -, ι, fr, -, w370961⟩ := (h y hy).2.1 _ rfl
  obtain ⟨ψ, mp, w628036⟩ := o.w038967 σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) (pj y hy) (G₁ y) (X y) (ε₁ y) (g y) _ (w536379 y hy)
    (hg y hy).1 (hg y hy).2 ((h y hy).2.2 (G y) (P y) (hc.patch y hy)).1
  obtain ⟨O, w983405, -, Φ, μ', mt, w938861, -⟩ := o.w700015 σ J J' D hD p U G G' P hc y hy
  have key := hC _ (X y) (D.K (G' y)) ψ _ _ b j μ ν (B * R ^ e / ρ ^ 2) w628036 fr fun i => ⟨o.w999878 σ J J' p U G G' P hc G₁ g f₁ w412269 hg
    y hy _ _ (X y) (ε₁ y) ψ (v i) (μ i) (ν i) (pj y hy) (w536379 y hy) mp w628036.1 (hμ i) (hν i), by
      rw [← (o.w130405 _ _ D.𝒢 _ (D.K (G' y)) _ b fr _ (μ i) ((o.w844658 _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨y, w983405⟩).2.1 (v i))
        ((o.w864864.1 _ _ _ J' _ _ _ _ (pj y hy)).2.2 _ (hμ i)).1).2.1 (w938861 y w983405 (v i) _ (hμ i))]
      exact o.w161335 _ _ D.𝒢 _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt y w983405 _ _ b fr (v i),
    hB J (G₁ y) _ (X y) (ε₁ y) (ν i) R ρ (w536379 y hy) (hν i) w588463 w873201 (fun m α => ⟨(hR m α).1, (hR m α).2 i⟩) hρ⟩
  have w770535 : ∀ β : Fin (D.K (G' y)).v857391 → ℂ, w142498 β = ‖ι (ev β)‖ ^ 2 := fun β => by
    rw [LinearIsometry.norm_map]
    exact (EuclideanSpace.norm_sq_eq (ev β)).symm
  have e0 : v858917 D.ϑ G' P y ![] = ι (ev ((D.K (G' y)).v500975 b [] (D.Ω (G' y) (P y)))) :=
    (w370961 (P y) 0 _ (fun i => i.elim0) fun i => i.elim0).trans (by rw [List.ofFn_zero])
  have e1 : v858917 D.ϑ G' P y v = _ := w370961 (P y) j _ μ hμ
  rw [w770535, w770535, ← e0, ← e1, ← mul_pow] at key
  have w475049 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key
  rw [← le_div_iff₀ (by positivity)]
  refine w475049.trans_eq ?_
  rw [← mul_div_assoc, div_pow, pow_mul, mul_assoc C, div_mul_eq_mul_div]

end w675311.w776185
