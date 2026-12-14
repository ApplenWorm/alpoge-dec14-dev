import P.M37873
set_option autoImplicit false
noncomputable section
namespace w228282.w468798.w799655
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem v532134 (m1 : w819929) {𝔫 : Lie g} {B : Submodule ℚ (w772616 g r ℚ)} {L : Sub r} (h : w279396 𝔫 B L) (A : v460876 (g + r) ℚ) :
    A ∈ mk false 𝔫 B L ↔ ∃ a ∈ 𝔫, ∃ v ∈ B, ∃ S ∈ L, A = v602622 0 a v S := by
  rw [((m1 g r).2.2.2 false 𝔫 B L h).1]
  exact ⟨fun ⟨c, hc, h⟩ => hc rfl ▸ h, fun h => ⟨0, fun _ => rfl, h⟩⟩
theorem w241209 (a : v460876 g ℚ) (v : w772616 g r ℚ) (S : w599178 r ℚ) :
    w228282.toC (v602622 0 a v S) = v602622 0 (w228282.toC a) (v.map Rat.cast) (S.map Rat.cast) := by rw [w703319, Rat.cast_zero]
theorem w768591 {m n : Type} : (0 : Matrix m n ℚ).map (Rat.cast : ℚ → ℂ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem w075141 : w228282.toC (0 : v460876 g ℚ) = 0 := w768591
theorem w606434 {G : ℕ} (T : w300491 G) (x y : v460876 G ℂ) : ev T (x - y) = ev T x - ev T y := by
  simp only [ev, Matrix.mul_sub, Matrix.sub_mul]

theorem w147802 (m1 : w819929) (w258653 : w781981) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {ζ : v460876 g ℂ} (h1 : w238469 ζ)
    (h2 : ζ * v708981 (w040329 (v918804 T)) = v708981 (w040329 (v918804 T)) * ζ) :
    ev T (v602622 0 ζ (-(ζ * v708981 (w340883 T))) (-((2 : ℂ)⁻¹ • w601501 (v708981 (w340883 T)) (ζ * v708981 (w340883 T))))) = 0 := by
  obtain ⟨w456038, -, w475049, -⟩ := w258653 g r T hT
  have w513829 : w238469 (v708981 (w040329 (v918804 T))) := w779766 hT.2.1
  rw [w203413] at w475049
  generalize v708981 (w340883 T) = u at *
  generalize v708981 (w040329 (v918804 T)) = j at *
  have h3 : w601501 (ζ * u) (j * u) = 0 := by
    have h4 : w601501 (ζ * u) (j * u) = -w601501 (ζ * u) (j * u) := by
      conv_lhs => rw [w931690 h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← w931690 w513829, w063415]
    exact (smul_eq_zero.1 ((two_smul ℂ _).trans (add_eq_zero_iff_eq_neg.2 h4))).resolve_left two_ne_zero
  have h4 : v602622 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • w601501 u (ζ * u))) * w779923 T =
      w779923 T * v602622 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • w601501 u (ζ * u))) := by
    rw [← sub_eq_zero, w475049, w474558 m1 h1 w513829, ← w315849]
    congr 1
    · rw [h2, sub_self]
    · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
      module
    · rw [w063415 u, ← w853254 (-(ζ * u)), map_sub, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
        w853254, w853254, h3]
      module
  rw [w889202 w456038, Matrix.sub_mul, ← h4, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_one (I • _), Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.mul_sub, Matrix.mul_assoc, w632412 w456038, Matrix.mul_zero]

theorem w141357 : w903270 := by
  intro m1 w258653 w605206 w883369 w953364 g r 𝔫 B L T H w881442 hN w323419 hH hUp hM
  have hT : T ∈ w982834 g r := hN.1
  obtain ⟨n0, -, w570428⟩ := ((w605206 g r T hT).2.1 𝔫 B L w881442).2.1 hN
  have z0 : w238469 (0 : v460876 g ℂ) := w770359
  have w708281 : ∀ a ∈ w228282.v015092 𝔫, w238469 a := fun a ha => w551332 w881442.1 ha
  have hA1 : ∀ A ∈ mk false 𝔫 B L, ∀ x ∈ H, w228282.toC A * x - x * w228282.toC A ∈ H := fun A hA x hx => by
    obtain ⟨a, v, S, h1, h2, rfl, -⟩ := hUp x hx
    exact hM A hA H 0 a v S h1 h2 hH fun y hy => hH y hy _ hx
  have hA2 : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, ∀ v ∈ B, v602622 0 (w228282.toC a * w228282.toC a' - w228282.toC a' * w228282.toC a)
      (w228282.toC a * v.map (Rat.cast : ℚ → ℂ)) 0 ∈ H := fun a ha a' ha' v w573381 => by
    have h1 := hM _ ((v532134 m1 w881442 _).2 ⟨a, ha, 0, B.zero_mem, 0, L.zero_mem, rfl⟩) H 0 (w228282.toC a')
      (v.map Rat.cast) 0 (w955214 (w881442.1 a' ha')) isSymm_zero hH fun x hx => by
        have h2 := H.neg_mem (hA1 _ ((v532134 m1 w881442 _).2 ⟨a', ha', v, w573381, 0, L.zero_mem, rfl⟩) x hx)
        rwa [neg_sub, w241209, w768591] at h2
    rwa [w241209, w450718 m1 (w955214 (w881442.1 a ha)) (w955214 (w881442.1 a' ha')), w768591, Matrix.mul_zero, sub_zero,
      w932000] at h1
  obtain ⟨H0, w152520⟩ : ∃ H0 : Submodule ℂ (v460876 g ℂ), ∀ a, a ∈ H0 ↔ v602622 0 a (0 : w772616 g r ℂ) 0 ∈ H :=
    ⟨H.comap (w906864 m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _), fun _ => Iff.rfl⟩
  obtain ⟨N, w194011⟩ : ∃ N : Submodule ℂ (w772616 g r ℂ), ∀ x, x ∈ N ↔ v602622 0 0 x 0 ∈ H ∧
      ∀ y : w772616 g r ℂ, (∀ a ∈ w228282.v015092 𝔫, a * y = 0) → w601501 x y = 0 :=
    ⟨H.comap (w906864 m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _) ⊓
      ⨅ (y : w772616 g r ℂ) (_ : ∀ a ∈ w228282.v015092 𝔫, a * y = 0), LinearMap.ker ((w176804 ℂ).flip y), fun x => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]; rfl⟩
  have hn : ∀ a ∈ w228282.v015092 𝔫, v602622 0 a (0 : w772616 g r ℂ) 0 ∈ H := fun a ha =>
    (w152520 a).1 (w121806 H0 (fun A hA => w357304 H0 (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      have h1 := hA2 a ha a' ha' 0 B.zero_mem
      rw [w768591, Matrix.mul_zero, ← w128584, ← w128584, ← w945738] at h1
      exact (w152520 _).2 h1) (w323419 A hA)) ha)
  have hact : ∀ (ζ : v460876 g ℂ) (v : w772616 g r ℂ) (S : w599178 r ℂ), w238469 ζ →
      (∀ b ∈ w228282.v015092 𝔫, ζ * b = b * ζ) → v602622 0 ζ v S ∈ H → ∀ a ∈ w228282.v015092 𝔫, a * v ∈ N := by
    intro ζ v S h1 h2 h3 a ha
    have h4 := hH _ (hn a ha) _ h3
    rw [w450718 m1 (w708281 a ha) h1, h2 a ha, sub_self, Matrix.mul_zero, sub_zero, w932000] at h4
    exact (w194011 _).2 ⟨h4, fun y hy => by rw [w931690 (w708281 a ha), hy a ha, w580215, neg_zero]⟩
  have hst : ∀ a ∈ w228282.v015092 𝔫, ∀ x ∈ N, a * x ∈ N := fun a ha x hx =>
    hact 0 x 0 z0 (fun _ _ => by rw [Matrix.zero_mul, Matrix.mul_zero]) ((w194011 x).1 hx).1 a ha
  have w051119 : ∀ x ∈ N, ∀ x' ∈ N, v602622 0 0 (0 : w772616 g r ℂ) (w601501 x x') ∈ H := fun x hx x' hx' => by
    have h1 := hH _ ((w194011 x).1 hx).1 _ ((w194011 x').1 hx').1
    rwa [w450718 m1 z0 z0, sub_self, Matrix.zero_mul, Matrix.zero_mul, sub_self] at h1
  have w086941 : ∀ h ∈ H, ∃ (n ζ : v460876 g ℂ) (x y : w772616 g r ℂ) (S : w599178 r ℂ),
      h = v602622 0 (n + ζ) (x + y) S ∧ n ∈ w228282.v015092 𝔫 ∧ w238469 ζ ∧
      ζ * v708981 (w040329 (v918804 T)) = v708981 (w040329 (v918804 T)) * ζ ∧ (∀ b ∈ w228282.v015092 𝔫, ζ * b = b * ζ) ∧
      (∀ z : v460876 g ℂ, (∀ b ∈ w228282.v015092 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧
      (∀ y : w772616 g r ℂ, (∀ a ∈ w228282.v015092 𝔫, a * y = 0) → ζ * y = 0) ∧ x ∈ N ∧ (∀ a ∈ w228282.v015092 𝔫, a * y = 0) ∧
      v602622 0 ζ y S ∈ H ∧ ∀ x ∈ N, ζ * x ∈ N := by
    intro h hh
    obtain ⟨a, v, S, h1, -, rfl, h2, h3⟩ := hUp h hh
    obtain ⟨ζ, w456038, w475049, w303567, w824431, w353047, w629055⟩ := w953364 g 𝔫 _ a n0 h1 h2 h3
    have w839076 : ∀ y : w772616 g r ℂ, (∀ a ∈ w228282.v015092 𝔫, a * y = 0) → ζ * y = 0 := fun y hy => by
      ext i j
      exact congrFun (w629055 (fun k => y k j) fun b hb => funext fun i => congrFun (congrFun (hy b hb) i) j) i
    have h4 := H.sub_mem hh (hn _ w456038)
    rw [w979114 m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h4
    obtain ⟨y, w223984, y2⟩ := w883369 g r 𝔫 _ N v n0 fun b hb => ⟨hact ζ v S w475049 w824431 h4 b hb, hst b hb⟩
    have h5 := H.sub_mem h4 ((w194011 _).1 w223984).1
    rw [w979114 m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h5
    refine ⟨a - ζ, ζ, v - y, y, S, by rw [sub_add_cancel, sub_add_cancel], w456038, w475049, w303567, w824431, w353047, w839076, w223984, y2, h5,
      fun x hx => ?_⟩
    have w911673 := hH _ h5 _ ((w194011 x).1 hx).1
    rw [w450718 m1 w475049 z0, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.zero_mul, sub_zero, w063415,
      ((w194011 x).1 hx).2 y y2, neg_zero] at w911673
    exact (w194011 _).2 ⟨w911673, fun y hy => by rw [w931690 w475049, w839076 y hy, w580215, neg_zero]⟩
  have hw : ∀ (a : v460876 g ℂ) (v : w772616 g r ℂ) S, w238469 a →
      v602622 0 a v S * v602622 1 0 0 0 - v602622 1 0 0 0 * v602622 0 a v S = v602622 0 0 v ((2 : ℂ) • S) := fun a v S ha => by
    rw [w474558 m1 ha z0]; simp [w580215]
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (v460876 (g + r) ℂ), ∀ z, z ∈ U ↔
      ∃ h ∈ H, h * v602622 1 0 (0 : w772616 g r ℂ) 0 - v602622 1 0 0 0 * h = z :=
    ⟨H.map (LinearMap.mulRight ℂ (v602622 1 0 0 0) - LinearMap.mulLeft ℂ (v602622 1 0 0 0)), fun _ => Iff.rfl⟩
  intro A hA
  obtain ⟨h, hh, e⟩ := (hU _).1 (hM A hA U 1 0 0 0 z0 isSymm_zero (fun k hk z hz => by
    obtain ⟨h, hh, rfl⟩ := (hU z).1 hz
    obtain ⟨n, ζ, x, y, S, rfl, a1, a2, -, w560602, -, w142267, a7, w955566, w595379, -⟩ := w086941 h hh
    obtain ⟨n', ζ', x', y', S', rfl, w747348, w583709, -, -, w623347, w355749, w331617, w709898, w069654, w976532⟩ := w086941 k hk
    have s1 : w238469 (n' + ζ') := (w660852 g ℂ).add_mem (w708281 _ w747348) w583709
    rw [hw _ _ _ ((w660852 g ℂ).add_mem (w708281 _ a1) a2), w450718 m1 s1 z0]
    have h1 := hH _ w069654 _ w595379
    rw [w450718 m1 w583709 a2, w623347 ζ w560602, sub_self, w355749 y w955566, w142267 y' w709898, sub_self] at h1
    refine (hU _).2 ⟨_, H.add_mem ((w194011 _).1 (N.add_mem (hst _ w747348 x a7) (w976532 x a7))).1
      (H.smul_mem (2 : ℂ)⁻¹ (H.add_mem (w051119 x' w331617 x a7) h1)), ?_⟩
    rw [w659188 m1, w651891 m1, w659188 m1]
    simp only [add_zero, mul_zero, smul_zero, zero_add]
    rw [hw _ _ _ z0, smul_inv_smul₀ two_ne_zero]
    congr 1
    · simp
    · simp [Matrix.mul_add, Matrix.add_mul, w355749 y w955566, w955566 n' w747348]
    · rw [← w853254 (x' + y'), map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, w853254, w853254,
        w853254, w853254, w063415 y' x, ((w194011 x).1 a7).2 y' w709898, ((w194011 x').1 w331617).2 y w955566, neg_zero, add_zero,
        zero_add]) fun x hx => (hU _).2 ⟨x, hx, rfl⟩)
  obtain ⟨a, ha, v, w573381, S, hS, rfl⟩ := (v532134 m1 w881442 A).1 hA
  obtain ⟨n, ζ, x, y, S', rfl, a1, a2, a3, -, -, w142267, a7, -, w595379, w506672⟩ := w086941 h hh
  rw [w241209, hw _ _ _ (w955214 (w881442.1 a ha)), hw _ _ _ ((w660852 g ℂ).add_mem (w708281 _ a1) a2)] at e
  obtain ⟨-, e1, e2⟩ := w108492 m1 e
  have w694113 := smul_right_injective _ (two_ne_zero (α := ℂ)) e2
  have hB : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, w228282.toC a * (w228282.toC a' * v708981 (w340883 T)) ∈ N := fun a ha a' ha' => by
    have h1 := w085446 (w570428 a' ha')
    rw [w203413, toR, w276835] at h1
    refine w144677 (N.comap (mulLeftLinearMap (Fin r) ℂ (w228282.toC a))) (fun w hw => (w194011 _).2 ⟨?_, fun y hy => ?_⟩) h1
    · have h2 := hA2 a ha 0 𝔫.zero_mem w hw
      rwa [w075141, Matrix.mul_zero, Matrix.zero_mul, sub_self] at h2
    · rw [mulLeftLinearMap_apply, w931690 (w955214 (w881442.1 a ha)), hy _ (w338315 ha), w580215, neg_zero]
  obtain ⟨y₀, w223984, y2⟩ := w883369 g r 𝔫 _ N (v708981 (w340883 T)) n0 fun b hb => ⟨w121806
    (N.comap (mulRightLinearMap (w613553 g) ℂ (v708981 (w340883 T)))) (fun A hA => w357304 _ (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      change w228282.toC (a * a' - a' * a) * v708981 (w340883 T) ∈ N
      rw [w945738, w128584, w128584, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      exact N.sub_mem (hB a ha a' ha') (hB a' ha' a ha)) (w323419 A hA)) hb, hst b hb⟩
  have h1 := w506672 _ w223984
  rw [Matrix.mul_sub, w142267 y₀ y2, sub_zero] at h1
  have h2 := w051119 _ w223984 _ h1
  rw [← w853254, map_sub, LinearMap.sub_apply, w853254, w853254, w063415 y₀, ((w194011 _).1 h1).2 y₀ y2, neg_zero,
    sub_zero] at h2
  refine ⟨_, H.sub_mem (H.add_mem (H.add_mem (hn _ (w338315 ha)) ((w194011 x).1 a7).1) w595379)
    (H.add_mem ((w194011 _).1 h1).1 (H.smul_mem (2 : ℂ)⁻¹ h2)), ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← w606434, ← w147802 m1 w258653 hT a2 a3, w241209, w651891 m1, w659188 m1, w659188 m1, w659188 m1,
    w979114 m1, w979114 m1, ← e1, ← w694113]
  congr 2 <;> simp

end w228282.w468798.w799655
