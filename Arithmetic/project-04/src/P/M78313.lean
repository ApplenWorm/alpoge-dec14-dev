module
public import P.M08695
public import P.M19372
public import P.M11482
public import P.M41270
public import P.M91246
public import P.M77296
public import P.M47446

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private lemma w156202 {W' : WeierstrassCurve ℂ} {Λ : PeriodPair}
    (hΛ : w266749 W' Λ) {u w : ℂ} (h : u - w ∈ Λ.lattice) :
    w778996 W' Λ u = w778996 W' Λ w := by
  have e := w078145 w532041 hΛ (u - w) w
  rwa [sub_add_cancel, (w827381 w532041 hΛ _).2 h, zero_add] at e

private lemma w998431 {τ₁ τ₂ : ℍ} {X : Matrix (Fin 2) (Fin 2) ℤ}
    (hX : w891620 X τ₁ τ₂) {W₁ W₂ : WeierstrassCurve ℂ} {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ γ : ℂ}
    (w760597 : w266749 W₂ Λ₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (w037732 : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (w177084 τ₂).lattice, z = c₂ * ω)
    (hγ : γ = c₂ * w668754 X τ₁ / c₁) {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (w778996 W₁ Λ₁ z) = w778996 W₂ Λ₂ (γ * z))
    {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}
    (he₁ : ∀ v, e₁ v = w778996 W₁ Λ₁ (c₁ * w030968 p v τ₁))
    (he₂ : ∀ v, e₂ v = w778996 W₂ Λ₂ (c₂ * w030968 p v τ₂)) (v : Fin 2 → ZMod p) :
    Ψ (e₁ v) = e₂ (X.map ((↑) : ℤ → ZMod p) *ᵥ v) := by
  rw [he₁, hΨ, he₂]
  refine w156202 w760597 ((w037732 _).2 ⟨_, w957323 hX p v, ?_⟩)
  rw [hγ]
  field_simp

omit [NumberField F] in
theorem w526476 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (hj : w420111 W ≠ 0)
    (hj' : w420111 W ≠ 1728) (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    {X X' : Matrix (Fin 2) (Fin 2) ℤ} (hX : w891620 X (f.τ a) (f.τ b))
    (hgen : ∀ Z, w891620 Z (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) → ∃ k : ℤ, Z = k • X') :
    ∃ k : ℤ, f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (k : ZMod p) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
  have hF := w532041
  obtain ⟨τ, hτ⟩ := w081133 f.ι (f.ι.comp (s : L →+* L))
  have hτ' : ∀ x, τ (f.ι x) = f.ι (s x) := hτ
  have w428092 : ∀ c : F →+* L, (W.map (f.ι.comp c)).map (τ : ℂ →+* ℂ) =
      W.map (f.ι.comp ((s : L →+* L).comp c)) := by
    intro c
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    simp [hτ']
  obtain ⟨w546547, w032096, w350875, hca, w141962⟩ := w201198 f hΔ a
  obtain ⟨w095679, w246440, w644505, hcb, w030264⟩ := w201198 f hΔ b
  obtain ⟨w907683, ca', w954376, w466561, w460057⟩ := w201198 f hΔ ((s : L →+* L).comp a)
  obtain ⟨w184613, w156478, w900884, w787745, w865342⟩ := w201198 f hΔ ((s : L →+* L).comp b)
  obtain ⟨w986238, -, w284325⟩ := w446935 (f.τ a) p w350875 hca w141962
  obtain ⟨w779527, -, w758808⟩ := w446935 (f.τ b) p w644505 hcb w030264
  obtain ⟨ea', -, w960564⟩ := w446935 (f.τ ((s : L →+* L).comp a)) p w954376 w466561 w460057
  obtain ⟨eb', hbb', w636199⟩ := w446935 (f.τ ((s : L →+* L).comp b)) p w900884 w787745 w865342
  obtain ⟨w475058, w613749, w873088⟩ := w992053 f hj hj' hp s a τ hτ' w350875 hca w141962 w954376 w466561
    w460057 (w428092 a)
  obtain ⟨w326978, w567088, w773264⟩ := w992053 f hj hj' hp s b τ hτ' w644505 hcb w030264 w900884 w787745
    w865342 (w428092 b)
  have hμ : ∀ ω ∈ (w177084 (f.τ a)).lattice, w668754 X (f.τ a) * ω ∈
      (w177084 (f.τ b)).lattice := w808334 hX
  have w814361 : w246440 * w668754 X (f.τ a) / w032096 ≠ 0 :=
    div_ne_zero (mul_ne_zero hcb (w431307 hX)) hca
  have hβ : ∀ ω ∈ w546547.lattice, w246440 * w668754 X (f.τ a) / w032096 * ω ∈ w095679.lattice := by
    intro ω hω
    obtain ⟨w644953, w829183, rfl⟩ := (w141962 ω).1 hω
    refine (w030264 _).2 ⟨_, hμ w644953 w829183, ?_⟩
    field_simp
  obtain ⟨Ψ, hΨ⟩ := w812011 hF w350875 w644505 hβ
  obtain ⟨w607208, hcomm⟩ :=
    w992122 hF τ (w428092 a) (w428092 b) w350875 w644505 w954376 w900884 w814361 hβ
  obtain ⟨w306442, w795795⟩ := w812011 hF w954376 w900884 w607208
  have w252474 : ca' * τ (w246440 * w668754 X (f.τ a) / w032096) / w156478 ≠ 0 :=
    div_ne_zero (mul_ne_zero w466561 ((map_ne_zero τ).2 w814361)) w787745
  have hμ' : ca' * τ (w246440 * w668754 X (f.τ a) / w032096) / w156478 ∈
      w036980 (w177084 (f.τ ((s : L →+* L).comp a))) (w177084 (f.τ ((s : L →+* L).comp b))) := by
    change ∀ ω ∈ (w177084 (f.τ ((s : L →+* L).comp a))).lattice, _ * ω ∈
      (w177084 (f.τ ((s : L →+* L).comp b))).lattice
    intro w644953 w829183
    obtain ⟨ω₁, hω₁, h1⟩ := (w865342 _).1 (w607208 _ ((w460057 _).2 ⟨w644953, w829183, rfl⟩))
    convert hω₁ using 1
    rw [div_mul_eq_mul_div, div_eq_iff w787745]
    linear_combination h1
  obtain ⟨Z, w512847, w031475⟩ := w346376 hμ' w252474
  obtain ⟨k, rfl⟩ := hgen Z w512847
  have w185948 := w998431 hX w644505 hca hcb w030264 rfl hΨ w284325 w758808
  have hγ : τ (w246440 * w668754 X (f.τ a) / w032096) =
      w156478 * w668754 (k • X') (f.τ ((s : L →+* L).comp a)) / ca' := by
    rw [w031475]
    field_simp
  have w540617 := w998431 w512847 w900884 w466561 w787745 w865342 hγ w795795 w960564 w636199
  have key : ∀ v, eb' ((w326978 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) =
      eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((w475058 • f.S s a) *ᵥ v)) := by
    intro v
    calc eb' ((w326978 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v))
        = w565881 (τ : ℂ →+* ℂ) (w428092 b) (w779527 (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) := by
          rw [w636199, w758808, w773264]
      _ = w565881 (τ : ℂ →+* ℂ) (w428092 b) (Ψ (w986238 v)) := by rw [w185948]
      _ = w306442 (w565881 (τ : ℂ →+* ℂ) (w428092 a) (w986238 v)) := hcomm Ψ w306442 hΨ w795795 _
      _ = w306442 (ea' ((w475058 • f.S s a) *ᵥ v)) := by rw [w960564, w284325, w873088]
      _ = eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((w475058 • f.S s a) *ᵥ v)) := w540617 _
  have w841431 : (w326978 • f.S s b) * X.map ((↑) : ℤ → ZMod p) =
      (k • X').map ((↑) : ℤ → ZMod p) * (w475058 • f.S s a) := by
    ext i j
    have h := hbb'.1 (key (Pi.single j 1))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact congrFun h i
  have w599416 : (k • X').map ((↑) : ℤ → ZMod p) = (k : ZMod p) • X'.map ((↑) : ℤ → ZMod p) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have w592651 : w326978 * w326978 = 1 := by rcases w567088 with rfl | rfl <;> simp
  have w647376 : f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (w326978 * w475058 * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
    calc f.S s b * X.map ((↑) : ℤ → ZMod p)
        = (w326978 * w326978) • (f.S s b * X.map ((↑) : ℤ → ZMod p)) := by rw [w592651, one_smul]
      _ = w326978 • ((w326978 • f.S s b) * X.map ((↑) : ℤ → ZMod p)) := by rw [smul_mul_assoc, smul_smul]
      _ = w326978 • ((k • X').map ((↑) : ℤ → ZMod p) * (w475058 • f.S s a)) := by rw [w841431]
      _ = (w326978 * w475058 * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
          rw [w599416, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, (k₀ : ZMod p) = w326978 * w475058 * k := by
    rcases w613749 with rfl | rfl <;> rcases w567088 with rfl | rfl
    exacts [⟨k, by ring⟩, ⟨-k, by push_cast; ring⟩, ⟨-k, by push_cast; ring⟩, ⟨k, by ring⟩]
  exact ⟨k₀, by rw [hk₀]; exact w647376⟩

end w387988.v622112
