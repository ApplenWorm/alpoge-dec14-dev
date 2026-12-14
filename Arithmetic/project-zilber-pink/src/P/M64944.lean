import P.M71452
import P.M01975
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing
variable {Λ : v574918 l} {ν μ : Fin l → ℤ}

variable (H R) in
def w369169 : Prop := ∀ (k : Type) [Field k] (_ : R →+* k) w (s s' : w427199 n k), w897359 H w s s' → ∃ a a' : w427199 n R, w897359 H w a a'
theorem Std.w153357 (σ : Std H) : ∃ c, 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → w753623 H R ∧ w112899 H R ∧ w141995 H R ∧ w369169 H R := by
  obtain ⟨c1, c0, h1⟩ := σ.w858857
  obtain ⟨c2, h2⟩ := w427502 (H := H)
  have := (Set.Finite.of_injOn (s := {w : w189449 l | ∀ b, ∃ a, H.wt a = w (H.wt b)}) (f := fun w b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun _ h => h) (fun _ _ _ _ e => σ.w973791 (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)).to_subtype
  choose w915672 h3 using fun w : {w : w189449 l | ∀ b, ∃ a, H.wt a = w (H.wt b)} => σ.w524655 w.2
  obtain ⟨w905775, h4⟩ := Finite.exists_le w915672
  refine ⟨c1 + c2 + w905775, by omega, fun R _ u => ⟨(h1 _ (by omega) R u).1, (h1 _ (by omega) R u).2, h2 _ (by omega) R u, fun k i φ w s s' h => ?_⟩⟩
  obtain ⟨d, d', e⟩ := h3 ⟨w, w467540 h.mon h.inv⟩ _ ((h4 _).trans (le_add_self : w905775 ≤ c1 + c2 + w905775))
  exact ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, s, s', h⟩ R _ u.exists_right_inv.choose_spec⟩
theorem w753623.w499190 (γ : w753623 H R) (δ : w112899 H R) (μ : w141995 H R) {k : Type} [Field k] (φ : R →+* k)
    (w153357 : ∀ w (s s' : w427199 n k), w897359 H w s s' → ∃ a a' : w427199 n R, w897359 H w a a') {g g' : w427199 n k} (hm : w954675 H.L g)
    (e : g * g' = 1) (p : g' ∈ w646443 H k Λ) (p' : g' ∈ w646443 H k (Λ : Set _)ᶜ) : ∃ w a a', w897359 H w a a' ∧ φ.mapMatrix a' * g ∈ G H Λ ⊤ := by
  have γ' := γ.map φ
  obtain ⟨u, u1, v, v1, w, h1⟩ := γ'.w826318 (fun f a b k z => map_intCast φ _ ▸ (μ f a b k z).map φ) (v011509.w546576 γ.w739279) hm e p p'
  obtain ⟨u', w780697, w991243, -⟩ := γ'.w086024 (w828747 u1)
  obtain ⟨r, -, r2, -⟩ := γ'.w086024 (w828747 v1)
  choose b hb using γ.w739279.base.1
  choose a ha using fun j => v011509.w463425 (v011509.w962140 (v011509.w962140 w991243 e) r2) (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v) (a j) (b j) * z j = 1 := ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (w828747 v1) (w202949 (v011509.w954821 z))
  obtain ⟨t, t2, w823203, -⟩ := γ'.w086024 t1
  have h2 : v174850 H w _ := h1.mul (v011509.w115973 (v011509.w954821 z))
  have e2 := v011509.w962140 (v011509.w962140 w991243 e) w823203
  have w066881 := ((γ'.w484050 (w828747 u1)).1.mul hm).mul (γ'.w484050 t1).1
  rw [← mul_assoc (u * g)] at e2 w066881
  have w694113 := mul_eq_one_comm.1 e2
  have s : w897359 H w _ _ := ⟨e2, w066881, h2, fun i j c p q => by
    have w271445 : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c) (p.trans (hb c).symm) w271445
    obtain rfl : a c = i := by_contra fun f => ha c (h1.v345744 w271445 q _ f)
    rw [v011509.w150603, mul_diagonal, p, v011509.w408466, hz]⟩
  obtain ⟨d, d', s'⟩ := w153357 w _ _ s
  refine ⟨w, d, d', s', (w897359.v584265 (δ.map φ) (w467540 h2 e2) s (s'.map φ)).2 ▸ ?_⟩
  have w374330 : ∀ {a}, a ∈ G H Λ ⊤ → a ∈ w646443 H k Λ := fun a _ b => w294660 (γ'.w484050 a).2 b (v011509.v674825 Λ)
  have := mul_mem (w847576 (δ.map φ) (w066881.v308409 e2) w694113 (h2.v308409 e2) (w467540 (h2.v308409 e2) w694113) (fun b f => by
    obtain ⟨a, ha⟩ := v011509.w463425 w694113 b
    exact not_not.1 (mt (h2.v308409 e2 a b) ha) ▸ by_contra fun z => ha (w992252.1 (mul_mem (w374330 t2) (mul_mem p (w374330 w780697))) a b z f)) w780697) t2
  rwa [mul_assoc (u * g), mul_assoc, mul_assoc (u * g), w823203, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 w991243, one_mul] at this
theorem v302180 {X : Type} (r : Setoid X) {L F : Set X} (f : F.Finite) (h : ∀ x ∈ L, ∃ y ∈ F, r x y) :
    ∃ s : Finset X, ↑s ⊆ L ∧ ∀ x ∈ L, ∃! y, y ∈ s ∧ r x y := by
  obtain ⟨s, s1, s2⟩ := (Set.surjOn_image (Quotient.mk r) L).exists_bijOn_subset
  have := (s2.finite_iff_finite.2 ((f.image (Quotient.mk r)).subset (by
    rintro _ ⟨x, a, rfl⟩; exact (h x a).imp fun y b => ⟨b.1, (Quotient.sound b.2).symm⟩)))
  lift s to Finset X using this
  exact ⟨s, s1, fun x a => let ⟨y, b, c⟩ := s2.surjOn ⟨x, a, rfl⟩
    ⟨y, ⟨b, Quotient.exact c.symm⟩, fun z d => s2.injOn d.1 b ((Quotient.sound d.2).symm.trans c.symm)⟩⟩
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : w777908 p φ)
include w
theorem w777908.v791575 {m : ℕ} (h : p.Coprime m) : IsUnit (m : R) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField R) h
  refine isUnit_of_map_unit (residue R) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue R) p, w.v163401.2 dvd_rfl, mul_zero, zero_add, ← map_natCast (residue R)] at e
theorem w777908.w117678 (j : ℕ) (a : R) (h : (p : R) ^ j ∣ φ a - a) : ∃ z < p ^ j, (p : R) ^ j ∣ a - z := by
  have := Fact.mk w.hp
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue R) p).symm.trans (w.v163401.2 dvd_rfl))
  induction j generalizing a with
  | zero => exact ⟨0, Nat.one_pos, by rw [pow_zero]; exact one_dvd _⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := (bot_le : ⊥ ≤ (ZMod.castHom (dvd_refl p) (ResidueField R)).fieldRange) ((Subfield.mem_bot_iff_pow_eq_self _ p (x := residue R a)).2 (by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, ← sub_sub_sub_cancel_left _ _ (φ a)]
      exact w.v163401.2 (dvd_sub ((dvd_pow_self _ j.succ_ne_zero).trans h) (Ideal.mem_span_singleton.1 (w.fr a)))))
    obtain ⟨b, hb⟩ := w.v163401.1 (show residue R (a - t.val) = 0 by
      rw [map_sub, map_natCast, ← ht, ← map_natCast (ZMod.castHom (dvd_refl p) (ResidueField R)), ZMod.natCast_zmod_val]; exact sub_self _)
    obtain rfl := sub_eq_iff_eq_add.1 hb
    obtain ⟨d, hd⟩ := h
    obtain ⟨z, w617143, y, w020316⟩ := ih b ⟨d, w.reg.left (by
      simp only [map_add, map_mul, map_natCast] at hd ⊢; linear_combination hd)⟩
    exact ⟨t.val + p * z, by have := t.val_lt; rw [pow_succ]; nlinarith, y, by push_cast; linear_combination p * w020316⟩
end
theorem w305675 (w644784 : w380013.w460388) : w556393.w829697 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.w153357
  refine (w725849.w370779 w644784 s c).imp fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := w433164 w644784 e
  have γ := (hc e.W (w.v791575 (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 w780697 => ?_, v302180 ⟨fun x x' => ∃ g : w427199 e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      w556393.w225860 p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z w617143 y w020316 using fun a b => w.w117678 (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.w836620 a b - g a b)
    obtain ⟨g', -, -, w731638⟩ := γ.w086024 g1
    have w236842 : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.w739279.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * w556393.w225860 p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [w556393.w225860, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, w573381⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (w556393.w225860 p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.v163401.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (w236842 k)).1, fun k => (abs_le.1 (w236842 k)).2⟩, fun a b => ⟨z a b, w617143 a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [w573381, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', w731638, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (w020316 a b)))
  exact co e.W (.id _) e.w836620 N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (w780697 a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)

end w581521.w476069
