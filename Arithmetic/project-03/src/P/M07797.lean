module
public import P.M70646
public import P.M02281
public import P.M85636
public import P.M87933

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {hT : w177396} {s : w119141} {d : ℕ} {Ω ψ φ : Type}

theorem w695717.w724801 (c : w695717 s ψ φ) {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (q w389306 : R) (f : φ) (j : w852238 s.σ.g) : g (c.v563462 q w389306 f j) = c.v563462 (g q) (g w389306) f j := by
  rcases j with i | (_ | _)
  · simp only [w695717.v563462]
    split_ifs <;> simp
  · simp [w695717.v563462]
  · simp [w695717.v563462]

private theorem w433795.w993628.w141350 {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
    {e : Fin (w738265 s.σ.g d) → X.K} {C : w433795 la X e} {c : w695717 s ψ φ}
    {lam : w962455 s.σ.g → ℝ} {B : ℝ} (F : C.w993628 c lam B) :
    Real.log (F.q : ℝ) ≤ B := by
  have hg : 1 ≤ 8 * (8 * s.σ.g - 8) := by have := s.σ.two_le; omega
  have hq : (2 : ℝ) ≤ F.q := by exact_mod_cast F.w176721
  have h0 : 0 ≤ Real.log (F.q : ℝ) := Real.log_nonneg (by linarith)
  have h1 := Real.log_le_log (by positivity) F.pow_le
  rw [Real.log_pow, Real.log_exp] at h1
  have h2 : (1 : ℝ) ≤ ((8 * (8 * s.σ.g - 8) : ℕ) : ℝ) := by exact_mod_cast hg
  nlinarith

private theorem w433795.w993628.w417486 {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
    {e : Fin (w738265 s.σ.g d) → X.K} {C : w433795 la X e} {c : w695717 s ψ φ}
    {lam : w962455 s.σ.g → ℝ} {B : ℝ} (F : C.w993628 c lam B) (hB : 0 ≤ B) :
    Real.log (F.U : ℝ) ≤ B := by
  have hU : (2 : ℝ) ≤ F.U := by exact_mod_cast F.w738851
  have h0 : 0 ≤ Real.log (F.U : ℝ) := Real.log_nonneg (by linarith)
  have h1 := F.w464261
  have h2 : 0 ≤ B / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) := by positivity
  linarith [F.w141350]

theorem w084521.w844162 (hs : s.w026923) (V : w084521 hT s d Ω) (c : w695717 s ψ φ)
    (hp : c.power = s.w441915) {δ : ℝ} (hδ : 0 < δ) (F : ∀ o, (V.C o).w993628 c (V.lam o) (δ * V.J o)) :
    ∃ t : w577912 s ψ φ V.v276569, ∀ o, (t.w560990 (V.v080867 o)).w776169 c ∧
      (V.C o).v005351 c (V.f o) (F o).U (F o).q (t.w560990 (V.v080867 o)) := by
  classical
  have hB : ∀ o, 0 ≤ δ * V.J o := fun o => mul_nonneg hδ.le (zero_le_one.trans (V.v207317 o))
  have hmax : ∀ o, δ * V.J o ≤ δ * max 1 (V.J o) := fun o =>
    mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  let w733712 : V.v276569 := ⟨fun o => ((F o).U : (V.X o).F),
    w314732.v481994 (fun o => (F o).U) δ fun o => ((F o).w417486 (hB o)).trans (hmax o)⟩
  let w309753 : V.v276569 := ⟨fun o => ((F o).U : (V.X o).F)⁻¹, w314732.v400669 w733712.2⟩
  let w343542 : V.v276569 := ⟨fun o => ((F o).q : (V.X o).F),
    w314732.v481994 (fun o => (F o).q) δ fun o => (F o).w141350.trans (hmax o)⟩
  let w920315 : V.v276569 := ⟨fun o => ((F o).q : (V.X o).F)⁻¹, w314732.v400669 w343542.2⟩
  have hU : w733712 * w309753 = 1 := w314732.w364123.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).w738851; omega))
  have hq : w343542 * w920315 = 1 := w314732.w364123.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).w176721; omega))
  obtain ⟨b, w105713, w865407, hbq, w114860, hb⟩ := V.w386029 hs hU hq
  obtain ⟨cls, w890153, w632393, hcan⟩ := V.w456874 hb fun f => c.v563462 w343542 w920315 f
  choose P hP using fun p => V.w848259 hb (c.first p) (c.second p) fun o => (F o).used p
  let w942729 : φ → V.v276569 := fun f => if c.ε f = 0 then w733712 else w309753
  let w729781 : φ → V.v276569 := fun f => if c.ε f = 0 then w309753 else w733712
  let ar : Fin s.β.r → V.v276569 := fun i => ⟨fun o => (V.C o).a i, V.w070338 i⟩
  let pt : φ → Fin s.β.r → Fin s.β.r → V.v276569 := fun f i j =>
    (ar j - ar i) * w942729 f ^ c.raise f i j * w729781 f ^ c.lower f i j
  let cp : φ → Fin s.β.r → Fin s.β.r → V.v276569 := fun f i j =>
    w942729 f * ⟨fun o => ((pt f i j).1 o)⁻¹, w314732.v400669 (pt f i j).2⟩
  set t : w577912 s ψ φ V.v276569 := ⟨b, cls, P, pt, cp⟩ with ht
  refine ⟨t, fun o => ?_⟩
  set v := V.v080867 o with w573381
  have w387345 : ∀ f, (t.w560990 v).small c f = v (w942729 f) := fun f => by
    rw [w577912.w590580]
    show v (if c.ε f = 0 then b.U else b.w622650) = v (if c.ε f = 0 then w733712 else w309753)
    rw [w105713, w865407]
  have hinv : ∀ f, v (w942729 f) * v (w729781 f) = 1 := fun f => by
    show v (if c.ε f = 0 then w733712 else w309753) * v (if c.ε f = 0 then w309753 else w733712) = 1
    split_ifs
    · rw [← map_mul, hU, map_one]
    · rw [← map_mul, mul_comm, hU, map_one]
  have w944225 : ∀ f, v (w729781 f) = (v (w942729 f))⁻¹ := fun f => eq_inv_of_mul_eq_one_right (hinv f)
  have hva : ∀ i, v (b.v080867 i) = (V.C o).a i := fun i => congrFun (hb o).value i
  have w167635 : ∀ f i j, v (pt f i j) =
      ((V.C o).a j - (V.C o).a i) * v (w942729 f) ^ c.raise f i j * v (w729781 f) ^ c.lower f i j := fun f i j => by
    show v ((ar j - ar i) * w942729 f ^ c.raise f i j * w729781 f ^ c.lower f i j) = _
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    rfl
  have hcp : ∀ f i j, v (cp f i j) = v (w942729 f) * (v (pt f i j))⁻¹ := fun f i j => by
    show v (w942729 f * _) = _
    rw [map_mul]
    rfl
  have w723382 : ∀ l, FinitePlace.mk l (v b.U) ≤ 1 := fun l => by
    rw [w105713, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  refine ⟨⟨(hb o).w380616, w632393 o c.tow405116, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hb o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f
    rw [hp]
    exact (hP f o).1
  · intro f
    show v (cls.scale f (.inl c.w296523)) = v b.q ^ _
    rw [w890153, hbq]
    simp [w695717.v563462]
  · intro f i hi
    show v (cls.scale f (.inl i)) = v b.w389306 ^ _
    have w713276 : i ≠ c.w296523 := by
      rintro rfl
      simp [v413650.v513519] at hi
    rw [w890153, w114860]
    simp [w695717.v563462, w713276]
  · intro f i j hij
    rw [w387345]
    show (v (b.v080867 j) - v (b.v080867 i)) * _ = _ * v (pt f i j)
    rw [hva, hva, w167635]
    calc _ = ((V.C o).a j - (V.C o).a i) * v (w942729 f) ^ c.raise f i j * (v (w942729 f) * v (w729781 f)) ^ c.lower f i j := by
          rw [hinv, one_pow, mul_one]
      _ = _ := by ring
  · intro f i j hij
    rw [w387345]
    show v (pt f i j) * v (cp f i j) = _
    have hu : v (w942729 f) ≠ 0 := left_ne_zero_of_mul_eq_one (hinv f)
    have hu' : v (w729781 f) ≠ 0 := right_ne_zero_of_mul_eq_one (hinv f)
    have w713276 : v (pt f i j) ≠ 0 := by
      rw [w167635]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 ((V.C o).injective.ne hij.symm)) (pow_ne_zero _ hu))
        (pow_ne_zero _ hu')
    rw [hcp, mul_left_comm, mul_inv_cancel₀ w713276, mul_one]
  · show v b.U = _
    rw [w105713]
    rfl
  · show v b.w622650 = _
    rw [w865407]
    rfl
  · show v b.q = _
    rw [hbq]
    rfl
  · show v b.w389306 = _
    rw [w114860]
    rfl
  · intro f η
    have h := hcan o f η
    simp only [c.w724801] at h
    exact h
  · intro f i j
    rw [w387345]
    show v (pt f i j) = _
    rw [w167635, w852813, div_eq_mul_inv, w944225, inv_pow]
  · intro f i j
    rw [w387345]
    show v (cp f i j) = v (w942729 f) / v (pt f i j)
    rw [hcp, div_eq_mul_inv]
  · intro p l hl w618899 z hz
    have hz' : z ∈ ((P p).w560990 v).v135461 (b.w560990 v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2 l hl w618899 (w723382 l) z hz'

end w439130.w250134
