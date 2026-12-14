import P.M36557
import P.M95820
import P.M13423
import P.M68241

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w632733.w816339
open Matrix w581521.L w581521.w234091
open W (w039537)
variable {D D' : w063846} {l m n : ℕ}

def c (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast
theorem w340233 (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ) : c (A * B) = c A * c B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w305053 (A B : Matrix (Fin m) (Fin n) ℤ) : c (A + B) = c A + c B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem w820338 (A B : Matrix (Fin m) (Fin n) ℤ) : c (A - B) = c A - c B := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem w475532 (k : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) : c (k • A) = (k : ℚ) • c A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem w598863 : c (1 : w427199 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w736449 {N : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} (h : w217210 N A B) : ∃ R, A = B + (N : ℤ) • R := by
  choose R hR using h
  exact ⟨of R, sub_eq_iff_eq_add'.1 (Matrix.ext hR)⟩
theorem w172346 {N : ℕ} {A B : w427199 n ℤ} : w217210 N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem w528135 (α : Matrix (Fin l) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) (y : w295602 n ℝ) : w039537 (α * β) y = w039537 α (w039537 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem w288143 (y : w295602 n ℝ) : w039537 (1 : w427199 n ℚ) y = y := (congrArg (· *ᵥ y) w261683).trans (one_mulVec y)
theorem w810688 {M : ℕ} (d : 3 ∣ M) {A : w427199 D.n ℤ} (g : w217210 M A 1) (h : D.Hom D (c A)) : ∃ γ ∈ D.w499190 M, ∀ y, v089970 γ y = w039537 (c A) y := by
  have e : w343542 (c A) = A.map (Int.cast : ℤ → ℝ) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have d0 : A.det ≠ 0 := fun z => by
    have := congrArg det (w172346.1 (w825642 d g))
    rw [← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact zero_ne_one this
  have r : w964983.w379299 D (A.map (Int.cast : ℤ → ℝ)) := ⟨⟨((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 d0)).isUnit, e ▸ w381899 h⟩,
    e ▸ (h.2 : ∀ y ∈ D.X, w343542 (c A) *ᵥ y ∈ D.X)⟩
  have k := congrArg det (w954675.w825663 r.1.2 (mul_nonsing_inv _ r.1.1))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (w084195 D.mem)] at k
  have u : IsUnit A.det := IsUnit.of_mul_eq_one A.det (Int.cast_injective (α := ℝ) (by
    rw [Int.cast_mul, Int.cast_det, Int.cast_one]; exact k))
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : w427199 D.n ℤ →+* w427199 D.n ℝ) := Matrix.map_injective Int.cast_injective
  refine ⟨⟨A, A⁻¹, mul_nonsing_inv _ u, nonsing_inv_mul _ u⟩, Subgroup.subset_closure ⟨⟨fun x => inj ?_, Set.Subset.antisymm
    (Set.image_subset_iff.2 r.2) fun x hx => ⟨_, (w964983.P.w049875 r).2 x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (mul_nonsing_inv _ r.1.1)).trans (one_mulVec x))⟩⟩, g⟩, fun y => (congrArg (· *ᵥ y) e).symm⟩
  rw [map_mul, map_mul, ← w964983.Y.w902578, ← w964983.Y.w902578]
  exact (r.1.2 _).trans (congrArg (fun v => ad D.L ℝ v * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) _ x i).symm))

variable (D D') in
structure w962288 (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (α' : Matrix (Fin D.n) (Fin D'.n) ℚ) (q : ℕ) : Prop where
  hom : D.Hom D' α ∧ D'.Hom D α'
  inv : α * α' = 1 ∧ α' * α = 1
  den : ∃ (a a' : ℕ), ∃ A A', c A = (a : ℚ) • α ∧ c A' = (a' : ℚ) • α' ∧ q = a * a'
variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ} {q : ℕ}
theorem w962288.symm (h : w962288 D D' α α' q) : w962288 D' D α' α q :=
  ⟨h.hom.symm, h.inv.symm, let ⟨a, a', A, A', e, e', f⟩ := h.den; ⟨a', a, A', A, e', e, f.trans (mul_comm _ _)⟩⟩
theorem w249320 (h : D.v463352 D' α) {N : ℕ} (d : ∀ i k, (α i k).den ∣ N) : ∃ α', w962288 D D' α α' (N ^ 2 * (w825663 D.L ℤ).det.natAbs) := by
  have sj := (w984431 h).2
  obtain ⟨n, L, y₀, p⟩ := D
  obtain ⟨n', L', w989465, p'⟩ := D'
  obtain ⟨rk, rfl : n = n', h⟩ := h
  change w427199 n ℚ at α
  have u : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (rk.symm.trans (rank_eq_finrank_span_cols _)))))
  have i := mul_nonsing_inv α u
  have i' := nonsing_inv_mul α u
  have a : ∀ x, ad L' ℚ (α *ᵥ x) = α * ad L ℚ x * α⁻¹ := fun x => by
    rw [show α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α from h.1 x, mul_assoc, i, mul_one]
  have k : αᵀ * (w825663 L' ℚ * α) = w825663 L ℚ := w307637 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w891079, w891079, a, a, mul_assoc α, mul_assoc α,
      trace_mul_comm]
    simp only [mul_assoc, i', mul_one]
    rw [← mul_assoc α⁻¹, i', one_mul]
  choose A hA using fun i k => show ∃ z : ℤ, (z : ℚ) = N * α i k from let ⟨t, e⟩ := d i k
    ⟨(α i k).num * t, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]⟩
  have eA : c (of A) = (N : ℚ) • α := Matrix.ext hA
  obtain ⟨s, hs⟩ : (w825663 L ℤ).det ∣ (w825663 L ℤ).det.natAbs := Int.dvd_natAbs.2 dvd_rfl
  refine ⟨α⁻¹, ⟨h, fun x => ?_, fun x hx => ?_⟩, ⟨i, i'⟩, N, N * (w825663 L ℤ).det.natAbs, _, s • ((w825663 L ℤ).adjugate * ((of A)ᵀ * w825663 L' ℤ)),
    eA, ?_, by rw [sq, mul_assoc]⟩
  · have := a (α⁻¹ *ᵥ x)
    rw [mulVec_mulVec, i, one_mulVec] at this
    show α⁻¹ * ad L' ℚ x = ad L ℚ (α⁻¹ *ᵥ x) * α⁻¹
    rw [this, ← mul_assoc, ← mul_assoc, i', one_mul]
  · obtain ⟨y, hy, rfl⟩ := sj hx
    exact Set.mem_of_eq_of_mem ((w528135 α⁻¹ α y).symm.trans (by rw [i', w288143])) hy
  have w456038 : αᵀ * c (w825663 L' ℤ) = c (w825663 L ℤ) * α⁻¹ := by
    rw [show c (w825663 L ℤ) = αᵀ * (c (w825663 L' ℤ) * α) from k.symm, mul_assoc, mul_assoc, i, mul_one]
  show c (s • ((w825663 L ℤ).adjugate * ((of A)ᵀ * w825663 L' ℤ))) = ((N * (w825663 L ℤ).det.natAbs : ℕ) : ℚ) • α⁻¹
  rw [w475532, w340233, w340233, show c (of A)ᵀ = (N : ℚ) • αᵀ from congrArg transpose eA, smul_mul_assoc, w456038, mul_smul_comm, ← mul_assoc, ← w340233,
    adjugate_mul, w475532, w598863, smul_mul_assoc, one_mul, Nat.cast_mul, ← Int.cast_natCast (w825663 L ℤ).det.natAbs, hs, Int.cast_mul]
  module

theorem move (fn : w365847) (b : w962288 D D' α α' q) {C : D.v410370} (C' : D'.v410370) {M L : ℕ} (p : 0 < M) (d : 3 ∣ M) (w763331 : 0 < L) (w269440 : q * M ∣ L)
    {σ : ℂ ≃+* ℂ} (z : σ (C'.ζ M) = C'.ζ M) {y y' u} (m : C.w180751 σ y y' u) (g : w217210 L (u L) 1) :
    w810138.F.v089376 D'.X (C'.θ M) σ (w039537 α y) (w039537 α y') := by
  have w := C.wf _ _ _ _ m
  obtain ⟨x, v, m', g'⟩ := (C'.ex M σ p d z).1 _ (b.hom.1.2 y w.1)
  obtain ⟨β, J, ⟨t, A, B, t0, hA, hB, l⟩, rfl⟩ := fn D D' C C' σ α y y' x u v b.hom.1 m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have w314287 := Nat.mul_pos t0 w763331
  have c1 : w217210 L (u' (t * L)) 1 := by
    have := w587449 (w608540 (A := u' (t * L))) (w917721 (w125699 (w.2.2.2.1 _ _ w314287 (dvd_mul_left L t))) g)
    rw [mul_one] at this
    exact w917721 (w125699 this) (w825642 (dvd_mul_left _ _) (e _ w314287))
  obtain ⟨T, e1⟩ := w736449 c1
  have e2 := w917721 (w125699 ((C'.wf _ _ _ _ m').2.2.2.1 M _ w314287 (((dvd_mul_left M q).trans w269440).mul_left t))) g'
  obtain ⟨R', w694113⟩ := w736449 (w641549 (e _ w314287))
  obtain ⟨R, w033666⟩ := w736449 (l _ w314287)
  generalize v (t * L) = V at e2 w033666
  have w574061 : V * A * u' (t * L) - ((t * L : ℕ) : ℤ) • (R * u' (t * L) + B * R') = B := by
    rw [w033666, Matrix.add_mul, Matrix.mul_assoc B, w694113, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  generalize R * u' (t * L) + B * R' = Y at w574061
  have w727708 : c V * α * c (u' (t * L)) - (L : ℚ) • c Y = β := smul_right_injective _ (Nat.cast_ne_zero.2 t0.ne' : (t : ℚ) ≠ 0) (by
    have := congrArg c w574061
    rw [w820338, w340233, w340233, w475532, show c A = _ from hA, show c B = _ from hB, Matrix.mul_smul, Matrix.smul_mul, Int.cast_natCast,
      Nat.cast_mul, mul_smul, ← smul_sub] at this
    exact this)
  obtain ⟨a, a', A₀, A₁, w085608, f1, rfl⟩ := b.den
  obtain ⟨k, hk⟩ := w269440
  have w586233 : c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁))) = β * α' := by
    rw [← w727708, e1]
    simp only [w305053, w820338, w475532, w340233, w598863, w085608, f1, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, b.inv.1, hk]
    push_cast
    module
  obtain ⟨γ, g1, g2⟩ := w810688 d (w917721 (fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl) e2) (by
    rw [w586233]
    exact ⟨fun x => by rw [Matrix.mul_assoc, b.hom.2.1, ← Matrix.mul_assoc, J.1, Matrix.mul_assoc, mulVec_mulVec], fun x hx =>
      Set.mem_of_eq_of_mem (w528135 β α' x) (J.2 _ (b.hom.2.2 x hx))⟩ :
        D'.Hom D' (c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁)))))
  have h1 := b.hom.1.2 y' w.2.1
  obtain ⟨h0, h2, s, s0, hs⟩ := (C'.ex M σ p d z).2 _ _ _ m' g'
  obtain ⟨s', s1, hs'⟩ := ((C'.base M p d).1.sep _ h1 _ h2).2 ⟨γ, g1, ((g2 (w039537 α y')).trans (by
    rw [w586233, ← w528135, Matrix.mul_assoc, b.inv.2, Matrix.mul_one]; rfl)).symm⟩
  exact ⟨h0, h1, s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul]; exact (eq_inv_smul_iff₀ s1).2 (hs'.symm.trans hs)⟩

end w581521.w632733.w816339
