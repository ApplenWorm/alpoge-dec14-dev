module
public import P.M39248
public import P.M02281
public import P.M82621

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

private theorem w559672.w708554 {s : w119141} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : w559672 s) (A : ℕ) (w775520 : w962455 s.σ.g → R) (w389306 : R) (i : w852238 s.σ.g) :
    φ (t.v563462 A w775520 w389306 i) = t.v563462 A (fun j => φ (w775520 j)) (φ w389306) i := by
  rcases i with i | (_ | _) <;> simp only [w559672.v563462] <;> (try split_ifs) <;> simp

variable {hT : w177396} {s : w119141} {d : ℕ} {Ω : Type} {V : w084521 hT s d Ω} {pivot : Fin (w406514 s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (w559672 s)}

private theorem w084521.w738680 (V : w084521 hT s d Ω) (x : ∀ o, (V.X o).F)
    (hx : ∀ o, ht (x o) ≤ c * V.J o) : ∃ y : V.v276569, ∀ o, V.v080867 o y = x o := by
  refine ⟨⟨x, w314732.v674953.mpr ⟨max c 0, fun o => (hx o).trans ?_⟩⟩, fun o => rfl⟩
  have h1 := V.tow936449.v207317 o
  calc c * V.J o ≤ max c 0 * V.J o := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ max c 0 * max 1 (V.J o) := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_max_right _ _)

private theorem w084521.v290977 (V : w084521 hT s d Ω) (x : V.v276569) :
    ∃ y : V.v276569, ∀ o, V.v080867 o y = (V.v080867 o x)⁻¹ :=
  ⟨⟨_, w314732.v400669 x.2⟩, fun _ => rfl⟩

theorem w785510.w047196 (hs : s.w026923) (h : ∀ o, w785510 V pivot A c δ o)
    (hΛ : ∀ o, (h o).w351979 = Λ) :
    ∃ D : w189896 s Λ V.v276569, ∀ o, (D.w560990 (V.v080867 o)).w776169 (w559672.v022429 Λ A pivot) ∧
      (h o).w012522 (D.w560990 (V.v080867 o)) := by
  classical
  obtain ⟨U, w255646⟩ := V.w738680 (c := c) (fun o => ((h o).U : (V.X o).F)) fun o =>
    (w229109 _).trans (h o).w417486
  obtain ⟨q, hqv⟩ := V.w738680 (c := c) (fun o => ((h o).q : (V.X o).F)) fun o =>
    (w229109 _).trans (h o).w141350
  obtain ⟨w622650, hUinv⟩ := V.v290977 U
  obtain ⟨w389306, w781514⟩ := V.v290977 q
  choose t htv using fun i => V.w738680 (c := c) (fun o => (h o).t i) fun o => (h o).w687456 i
  choose w775520 w132991 using fun i => V.v290977 (t i)
  simp only [w255646, hqv, htv] at hUinv w781514 w132991
  have w492985 : U * w622650 = 1 := Subtype.ext <| funext fun o => by
    change V.v080867 o (U * w622650) = V.v080867 o 1
    rw [map_mul, map_one, w255646, hUinv, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).w222319.ne')]
  have w985840 : q * w389306 = 1 := Subtype.ext <| funext fun o => by
    change V.v080867 o (q * w389306) = V.v080867 o 1
    rw [map_mul, map_one, hqv, w781514, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).q_pos.ne')]
  obtain ⟨b, w105713, w947595, hbq, w803344, hb⟩ := V.w386029 hs w492985 w985840
  let sc : Λ → w852238 s.σ.g → V.v276569 := fun f => f.1.v563462 A w775520 w389306
  have w890153 : ∀ o (f : Λ) i, V.v080867 o (sc f i) = (h o).v563462 f.1 i := fun o f i => by
    simp only [sc, w559672.w708554, w132991, w781514]
  obtain ⟨cl, w005232, w632393, hcan⟩ := V.w456874 hb sc
  let B : Λ → Matrix (Fin (w406514 s.σ.g 4)) (Fin (w406514 s.σ.g 4)) V.v276569 := fun f =>
    Matrix.of fun l a => ((cl.table f (f.1.line l)).τ (f.1.w818079 l a)).coeff (f.1.index l)
  have hB : ∀ o (f : Λ), (B f).map (V.v080867 o) = (V.C o).w205987 (V.f o) f.1 ((h o).v563462 f.1) := by
    intro o f
    ext l a
    have := (hcan o f (f.1.line l)).trace (f.1.w818079 l a)
    simp only [w950109.w560990, w130153.w560990, w890153] at this
    simp only [B, Matrix.map_apply, Matrix.of_apply, w433795.w205987, ← this, Polynomial.coeff_map]
  have hinv : ∀ o (f : Λ), ∃ N : Matrix (Fin (w406514 s.σ.g 4)) (Fin (w406514 s.σ.g 4)) (V.X o).F, N * (V.C o).w205987 (V.f o) f.1 ((h o).v563462 f.1) = 1 := by
    intro o f
    have hf : f.1 ∈ (h o).w351979 := (hΛ o).symm ▸ f.2
    rcases hf with ⟨l, hl⟩ | ⟨v, w573381⟩
    · obtain ⟨N, hN, -⟩ := ((h o).w409131 l).inverse
      exact ⟨N, by rw [← hl]; exact hN⟩
    · obtain ⟨N, hN, -⟩ := ((h o).w517418 v).inverse
      exact ⟨N, by rw [← w573381]; exact hN⟩
  have hleft : ∀ f : Λ, ∃ N : Matrix _ _ V.v276569, N * B f = 1 := fun f =>
    w314732.w218659 (B f) fun o => by
      rw [Matrix.linearIndependent_cols_iff_isUnit]
      change IsUnit ((B f).map (V.v080867 o))
      rw [hB o f]
      obtain ⟨N, hN⟩ := hinv o f
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hN)
  choose N' hN' using hleft
  let θ : Λ → Fin (w406514 s.σ.g 4) → V.v276569 := fun f a =>
    if f.1.infinite then t ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩ * w389306 ^ 8 else 1
  let M : Λ → Fin (w406514 s.σ.g 4) → V.v276569 := fun f j =>
    U * q ^ (8 * f.1.v495401) * sc f (s.w158312 pivot) * N' f pivot j
  have w637352 : ∀ (f : Λ) a, ∑ l, M f l * B f l a =
      if a = pivot then U * q ^ (8 * f.1.v495401) * sc f (s.w158312 a) else 0 := by
    intro f a
    have := congr_fun (congr_fun (hN' f) pivot) a
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [M, mul_assoc, ← Finset.mul_sum, this]
    by_cases ha : a = pivot
    · subst ha
      simp
    · simp [ha, Ne.symm ha]
  have w815473 : ∀ o (f : Λ), V.v080867 o (cl.scale f (.inr true)) = 1 := fun o f => by
    rw [w005232, w890153]
    simp [w559672.v563462]
  refine ⟨⟨b, cl, θ, M⟩, fun o => ⟨⟨(hb o).w380616, w632393 o _, fun f => w815473 o f, fun f a => ?_,
    fun f i hi hi' => ?_, fun f a => ?_⟩, ⟨?_, ?_, fun f η => ?_, fun f a => ?_, fun f N hN j => ?_⟩⟩⟩
  · change V.v080867 o (θ f a) * V.v080867 o (cl.scale f (s.w158312 a)) = V.v080867 o b.w389306 ^ (8 * f.1.v495401)
    rw [w005232, w890153, w803344, w781514]
    simp only [θ, w559672.v563462, w559672.v495401, v413650.v715385]
    split_ifs with hinf
    · rw [map_mul, map_pow, htv, w781514, mul_one, mul_assoc, mul_left_comm,
        mul_inv_cancel₀ ((h o).w796742 _), mul_one]
    · simp
  · change V.v080867 o (cl.scale f (.inl i)) = V.v080867 o b.w389306 ^ (A * f.1.v495401)
    rw [w005232, w890153, w803344, w781514]
    simp only [w559672.v563462, w559672.v495401]
    split_ifs with hinf h4
    · omega
    · simp
    · simp
  · have := congrArg (V.v080867 o) (w637352 f a)
    simp only [map_sum, map_mul, map_pow, apply_ite (V.v080867 o), map_zero] at this
    change ∑ l, V.v080867 o (M f l) * (((cl.table f (f.1.line l)).τ (f.1.w818079 l a)).map (V.v080867 o)).coeff
        (f.1.index l) = if a = pivot then V.v080867 o b.U * V.v080867 o b.q ^ (8 * f.1.v495401) *
          V.v080867 o (cl.scale f (s.w158312 a)) else 0
    rw [w105713, hbq, w005232]
    simpa only [B, Matrix.of_apply, Polynomial.coeff_map] using this
  · change V.v080867 o b.w622650 = _
    rw [w947595, hUinv]
  · change V.v080867 o b.w389306 = _
    rw [w803344, w781514]
  · have := hcan o f η
    simp only [w890153] at this
    exact this
  · change V.v080867 o (θ f a) = _
    simp only [θ]
    split_ifs
    · rw [map_mul, map_pow, htv, w781514]
    · exact map_one _
  · have w428092 : (N' f).map (V.v080867 o) * (V.C o).w205987 (V.f o) f.1 ((h o).v563462 f.1) = 1 := by
      rw [← hB o f, ← Matrix.map_mul, hN' f, Matrix.map_one _ (map_zero _) (map_one _)]
    have w862039 := Matrix.left_inv_eq_left_inv hN w428092
    change V.v080867 o (M f j) = _
    rw [w862039]
    simp only [M, map_mul, map_pow, w255646, hqv, w890153, Matrix.map_apply]

end w439130.w250134
