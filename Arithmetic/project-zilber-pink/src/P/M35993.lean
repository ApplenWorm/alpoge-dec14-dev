import P.M94854
import P.M69088
import P.M13236
import P.M30728

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
section
variable {n l : ℕ} {H : w692049.w555103 n l} {Λ : w476069.v574918 l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : w427199 n R}
theorem w801746 : w925180 H μ g ↔ g.BlockTriangular fun i => OrderDual.toDual (H.wt i ⬝ᵥ μ) := ⟨fun h i j a => h i j a, fun h _ _ a => h a⟩
theorem w925180.mul (h : w925180 H μ g) (h' : w925180 H μ g') : w925180 H μ (g * g') := w801746.2 ((w801746.1 h).mul (w801746.1 h'))
theorem w925180.v308409 (h : w925180 H μ g) (u : IsUnit g) : w925180 H μ g⁻¹ :=
  haveI := u.invertible
  w801746.2 (blockTriangular_inv_of_blockTriangular (w801746.1 h))
theorem w925180.map {R' : Type} [CommRing R'] (h : w925180 H μ g) (f : R →+* R') : w925180 H μ (g.map f) := fun i j a =>
  (congrArg f (h i j a)).trans (map_zero f)
theorem w393052 (u : IsUnit g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  ⟨mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)⟩
theorem map_inv' {R' : Type} [CommRing R'] (u : IsUnit g) (f : R →+* R') : g⁻¹.map f = (g.map f)⁻¹ :=
  (inv_eq_right_inv (by rw [← Matrix.map_mul, (w393052 u).1, Matrix.map_one _ (map_zero f) (map_one f)])).symm
variable (H μ) in
def w801853 (g g' : w427199 n R) : Prop := IsUnit g ∧ ∃ k, IsUnit k ∧ w925180 H μ k ∧ g' = g * k
theorem w801853.u (h : w801853 H μ g g') : IsUnit g' := let ⟨a, _, b, _, e⟩ := h; e ▸ a.mul b
theorem w801853.symm (h : w801853 H μ g g') : w801853 H μ g' g := let ⟨_, k, b, c, e⟩ := h
  ⟨h.u, k⁻¹, isUnit_nonsing_inv_iff.2 b, c.v308409 b, by rw [e, Matrix.mul_assoc, (w393052 b).1, Matrix.mul_one]⟩
theorem w801853.trans {g''} (h : w801853 H μ g g') (h' : w801853 H μ g' g'') : w801853 H μ g g'' :=
  let ⟨a, k, b, c, e⟩ := h
  let ⟨_, k', b', c', e'⟩ := h'
  ⟨a, k * k', b.mul b', c.mul c', by rw [e', e, Matrix.mul_assoc]⟩
theorem w801853.v376620 (u : IsUnit g) (u' : IsUnit g') (h : w925180 H μ (g⁻¹ * g')) : w801853 H μ g g' :=
  ⟨u, _, (isUnit_nonsing_inv_iff.2 u).mul u', h, by rw [← Matrix.mul_assoc, (w393052 u).1, Matrix.one_mul]⟩
theorem w801853.f (h : w801853 H μ g g') : w925180 H μ (g⁻¹ * g') := by
  obtain ⟨a, k, -, c, rfl⟩ := h
  rwa [← Matrix.mul_assoc, (w393052 a).2, Matrix.one_mul]
theorem w801853.left {a} (h : w801853 H μ g g') (u : IsUnit a) : w801853 H μ (a * g) (a * g') :=
  let ⟨b, k, c, d, e⟩ := h
  ⟨u.mul b, k, c, d, by rw [e, Matrix.mul_assoc]⟩
theorem w801853.map {R' : Type} [CommRing R'] (h : w801853 H μ g g') (f : R →+* R') : w801853 H μ (g.map f) (g'.map f) :=
  let ⟨b, k, c, d, e⟩ := h
  ⟨b.map f.mapMatrix, k.map f, c.map f.mapMatrix, d.map f, by rw [e, Matrix.map_mul]⟩
theorem w883293 {R' : Type} [CommRing R'] {Lt : w148367 n} (h : L.w954675 Lt g) (f : R →+* R') : L.w954675 Lt (g.map f) := fun y => by
  have e : ∀ x, (ad Lt R x).map f = ad Lt R' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.w963047, L.w963047, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (·.map f) (h (Pi.single i 1))
  have s : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun j => by simp [Pi.single_apply, apply_ite f]
  simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ f ∘ Pi.single i 1 from
    funext (RingHom.map_mulVec f g _), s] at this
  rw [mulVec_smul, L.w758509, L.w758509, mul_smul_comm, smul_mul_assoc, this]
theorem w493476 (σ : w476069.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : w427199 n F} (h : g ∈ w476069.G H Λ A) : IsUnit g :=
  IsUnit.of_mul_eq_one _ (w790433 σ h).2.1
theorem w145740 {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ w476069.T H ⊤) : g.map φ ∈ w476069.T H ⊤ :=
  (w476069.w935568 fun ν u _ _ => Submonoid.mem_comap.2 ((w476069.w956639 φ ν u).symm ▸ w476069.w553200 ν trivial trivial) :
    w476069.T H ⊤ ≤ (w476069.T H ⊤).comap φ.mapMatrix) h
theorem w570282 (σ : w476069.Std H) {w t : w427199 n ℂ} (hw : w ∈ w476069.N H Λ ⊤) (ht : t ∈ w476069.T H ⊤) (τ : ℂ →+* ℂ) : w801853 H μ w (t * w.map τ) := by
  obtain ⟨c, hc⟩ := w476069.v011509.w321958 σ
  obtain ⟨-, ω, m, -⟩ := (hc c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).w049119 hw
  have u := w493476 σ hw.1
  refine .v376620 u ((w493476 σ (Λ := Λ) (w476069.w202949 ht)).mul (u.map τ.mapMatrix)) fun i j a => ?_
  exact w476069.v011509.v174850.v156606 (w := ω) ((w476069.v011509.w115973 ht).mul fun a b f => (congrArg τ (m a b f)).trans (map_zero τ)) (m.v308409 (w393052 u).1) i j
    fun e => by rw [sub_eq_zero.1 e] at a; exact a.false
theorem w713754 {Z : w295602 n ℂ} (h : w135607 H μ Λ Z) : IsUnit (ex H Z) := by
  have h1 : ∀ i j, ad H.L ℂ Z i j ≠ 0 → H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ := fun i j e => by
    rw [ad, Matrix.sum_apply] at e
    obtain ⟨k, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
    rw [H.w779923 k j i fun z => e (by simp [z]), add_dotProduct, (h k (left_ne_zero_of_mul e)).1]
    omega
  have h2 : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : w427199 n ℂ) i j := fun i j e => by
    have a : ad H.L ℂ Z i j = 0 := by_contra fun z => (h1 i j z).not_ge e
    have b : (ad H.L ℂ Z ^ 2) i j = 0 := by
      rw [sq, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by_contra fun z =>
        ((h1 _ _ (left_ne_zero_of_mul z)).trans (h1 _ _ (right_ne_zero_of_mul z))).not_ge e
    simp [ex, a, b]
  have h3 : (ex H Z).BlockTriangular fun i => H.wt i ⬝ᵥ μ := fun i j a =>
    (h2 i j a.le).trans (one_apply_ne fun e => by rw [e] at a; exact a.false)
  rw [isUnit_iff_isUnit_det, h3.det, Finset.prod_eq_one fun a _ => ?_]
  · exact isUnit_one
  rw [show (ex H Z).toSquareBlock _ a = 1 from Matrix.ext fun i j => (h2 _ _ (j.2.trans i.2.symm).le).trans (by
    simp [Matrix.one_apply, Subtype.ext_iff]), det_one]
end
section
variable {p : ℕ} {e : Loc p} {Λ : w476069.v574918 e.l} {b h h' : w427199 e.s.N e.K}
theorem w519196 (k : ℕ) : ∀ a ∈ e.W.toSubring, (e.σ ^ k : e.K ≃+* e.K).toRingHom a ∈ e.W.toSubring := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih => exact fun a h => pow_succ e.σ k ▸ ih _ (e.w836620 ⟨a, h⟩).2
theorem w026165 : ∀ a ∈ e.W.toSubring, e.σ.symm.toRingHom a ∈ e.W.toSubring := fun a h => (e.w285451 _).2 (by
  refine ((e.v.fr _).1.symm.trans (congrArg e.v.ν (e.hK.1 (e.σ.symm a)).symm)).trans_le ?_
  rw [e.σ.apply_symm_apply]
  exact (e.w285451 _).1 h)
theorem w994034 : (e.H.w857491 e.μ e.ϖ).map e.σ = e.H.w857491 e.μ e.ϖ := (w476069.w956639 e.σ.toRingHom e.μ e.ϖ).trans
  (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))
theorem w381248 (hb : b ∈ w476069.G e.H Λ ⊤) (σb : b.map e.σ = b) (x : e.w698149 Λ e.μ b h) (N : ℕ) : e.w698149 Λ e.μ b (e.w539019 b N h) := by
  induction N with
  | zero => exact x
  | succ N ih =>
    obtain ⟨a, k, c, k', c', d⟩ := ih
    have m := fun {g} => w303071 (H := e.H) (Λ := Λ) (g := g) two_ne_zero.isUnit (e.σ ^ 1 : e.K ≃+* e.K).toRingHom (w519196 1)
    rw [pow_one] at m
    refine ⟨mul_mem hb (w303071 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) a), _, m c, _, m c', ?_⟩
    have := congrArg (·.map e.σ) d
    simp only [Matrix.map_mul, σb, w994034] at this
    rw [Loc.w539019, Matrix.mul_inv_rev, Matrix.mul_assoc _ b⁻¹, (w790433 e.hH.1 hb).2.2, Matrix.mul_one, Matrix.map_mul, σb,
      ← Matrix.mul_assoc]
    exact (map_inv' (w493476 e.hH.1 a) e.σ.toRingHom ▸ this :)
theorem w274544 (x : e.w698149 Λ e.μ b h) : ∃ h' ∈ w476069.G e.H Λ ⊤, e.w660190 h h' ∧
    ∃ k ∈ w476069.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.w857491 e.μ e.ϖ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have m := w303071 two_ne_zero.isUnit e.σ.symm.toRingHom w026165 (w790433 e.hH.1 c').1
  refine ⟨_, mul_mem a (w665324 le_rfl le_top m), ⟨_, w665324 le_top le_rfl m, rfl⟩, _, mul_mem (w790433 e.hH.1 m).1 c, ?_⟩
  rw [Matrix.map_mul, show (k'⁻¹.map e.σ.symm.toRingHom).map e.σ = k'⁻¹ from Matrix.ext fun _ _ => e.σ.apply_symm_apply _,
    Matrix.mul_inv_rev, Matrix.mul_assoc _ h⁻¹, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k'⁻¹, d, Matrix.mul_assoc _ k',
    (w790433 e.hH.1 c').2.1, Matrix.mul_one, Matrix.mul_assoc]
theorem Loc.w660190.symm (x : e.w660190 h h') : e.w660190 h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (w790433 e.hH.1 a).1, by rw [b, Matrix.mul_assoc, (w790433 e.hH.1 a).2.1, Matrix.mul_one]⟩
theorem Loc.w660190.trans {h''} (x : e.w660190 h h') (y : e.w660190 h' h'') : e.w660190 h h'' :=
  let ⟨k, a, b⟩ := x
  let ⟨k', a', b'⟩ := y
  ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem Loc.w660190.v480059 {f : ℕ} (x : e.w660190 h (h.map (e.σ ^ f : e.K ≃+* e.K))) (i : ℕ) :
    e.w660190 h (h.map (e.σ ^ (f * i) : e.K ≃+* e.K)) := by
  induction i with
  | zero => exact ⟨1, one_mem _, (Matrix.mul_one h).symm⟩
  | succ i ih =>
    obtain ⟨k, a, b⟩ := x
    refine ih.trans ⟨_, w303071 two_ne_zero.isUnit _ (w519196 (f * i)) a, ?_⟩
    rw [Nat.mul_succ, pow_add]
    exact (congrArg (·.map (e.σ ^ (f * i) : e.K ≃+* e.K)) b).trans Matrix.map_mul
theorem w582638 {ϱ : w427199 e.s.N ℂ} (u : IsUnit ϱ) {τ : ℂ ≃+* ℂ} (x : ϱ⁻¹ * ϱ.map τ ∈ w476069.T e.H ⊤) (i : ℕ) :
    ϱ⁻¹ * ϱ.map (τ ^ i : ℂ ≃+* ℂ) ∈ w476069.T e.H ⊤ := by
  induction i with
  | zero => exact (show ϱ⁻¹ * ϱ = 1 from (w393052 u).2).symm ▸ one_mem _
  | succ i ih =>
    have := mul_mem x (w145740 τ.toRingHom ih)
    rw [Matrix.map_mul, map_inv' u, Matrix.mul_assoc, ← Matrix.mul_assoc (ϱ.map τ),
      show ϱ.map τ * (ϱ.map τ.toRingHom)⁻¹ = 1 from (w393052 (u.map τ.toRingHom.mapMatrix)).1, Matrix.one_mul] at this
    rw [pow_succ']
    exact this
theorem w271229 {ϱ : w427199 e.s.N ℂ} (u : IsUnit ϱ) {j : w427199 e.s.N e.K} (t : e.w036862 ϱ j) (s : e.S ((j - 1) ^ e.s.N)) (i) :
    e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1 := by
  obtain ⟨d, hd⟩ := w476069.w358790 t.2
  let f := (w391106 (w393052 u).2 (w393052 u).1).comp e.K.subtype.mapMatrix
  have h1 : e.C ((j - 1) ^ e.s.N) * ϱ = ϱ * diagonal ((d - 1) ^ e.s.N) := by
    rw [← diagonal_pow, show diagonal (d - 1) = diagonal d - 1 from (diagonal_sub d 1).symm, ← hd,
      show ϱ⁻¹ * e.C j * ϱ = f j from rfl, ← map_one f, ← map_sub, ← map_pow, show f _ = ϱ⁻¹ * e.C _ * ϱ from rfl,
      Matrix.mul_assoc, ← Matrix.mul_assoc, (w393052 u).1, Matrix.one_mul]
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (ϱ k i)) ⟨i, Finset.mem_univ i⟩
  obtain ⟨k', h0⟩ := w476069.v011509.w463425 (w393052 u).1 i
  have h2 : 0 < e.w.V.valuation (ϱ k i) := ((Valuation.pos_iff _).2 h0).trans_le (hk k' (Finset.mem_univ _))
  have h3 : e.w.V.valuation ((e.C ((j - 1) ^ e.s.N) * ϱ) k i) < e.w.V.valuation (ϱ k i) := by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ h2.ne' fun l _ => ?_
    exact (e.w.V.valuation.map_mul _ _).trans_lt
      ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.v269580.2 (s k l))))
  rw [h1, mul_diagonal, map_mul, mul_lt_iff_lt_one_right h2, Pi.pow_apply, map_pow] at h3
  rw [hd, diagonal_apply_eq]
  exact e.v269580.1 (not_le.1 fun a => h3.not_ge (one_le_pow₀ a))
end
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p}
theorem w588642.v099498 {P : w300491 e} {c x h} (a : w588642 P c x h) (g) : w588642 (P.v099498 g) c x (e.C g * h) := by
  obtain ⟨a1, a2, Q, ⟨d, c, α, hk, e1, e2, w694113⟩, k, E₀, on, w033666⟩ := a
  exact ⟨a1, a2, Q.v099498 g, ⟨d, c, α, hk, e1, e2, (Matrix.mul_assoc _ _ _).trans (congrArg _ w694113)⟩, k, E₀, on,
    (congrArg _ w033666).trans (Matrix.mul_assoc _ _ _).symm⟩
theorem Eq.rfl' (P : w300491 e) : Eq P P := ⟨1, Nat.coprime_one_left p, 1, w150567, (w221738 _).symm, by rw [w410623, Matrix.one_mul],
  by rw [w501138, Matrix.mul_one]⟩
theorem w801728 {P : w300491 e} {c x h} (a : w588642 P c x h) : w773707 (e.v.σ ^ 0) P P := by
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨c, x, x, h, a, a, fun _ => rfl, P.y, fun _ => 1, 1, P.E, (C.one _ hy _ _).2 ⟨1, one_mem _, by simp [v089970],
    fun _ _ i j => by simp⟩, fun M _ _ => w206640.2 fun q => ?_, (Matrix.one_mul P.a).symm ▸ Eq.rfl' P⟩
  rw [show w933418.w277309 (1 : w427199 D.n ℤ) = 1 from K.w086039, w410623]
  exact w238908 (norm_nonneg _)

omit [Fact p.Prime] in
theorem pass (good : w101002) (grp : w993993) (red : w883958) (w042884 : w049651) (w165869 : w874511) (w739387 : w771909) (w371900 : w787922) (w822040 : w604465) : w637745 :=
    fun D C g w996693 => by
  obtain ⟨cG, hG, good⟩ := good g.tow681938
  obtain ⟨c1, -, grp⟩ := grp D C g w996693
  obtain ⟨c2, -, red⟩ := red D C g w996693
  obtain ⟨w915672, -, w042884⟩ := w042884 D C g w996693
  obtain ⟨w905775, -, w165869⟩ := w165869 D C g w996693
  obtain ⟨w383179, -, w739387⟩ := w739387 D C g w996693
  obtain ⟨w550517, -, w371900⟩ := w371900 D C g w996693
  obtain ⟨w548892, -, w822040⟩ := w822040 D C g w996693
  obtain ⟨w450000, w532320⟩ : ∃ w450000, w450000 = c1 + c2 + w915672 + w905775 + w383179 + w550517 + w548892 + cG + 3 := ⟨_, rfl⟩
  have hk : 0 < cG * w450000 := Nat.mul_pos hG (by omega)
  have le : w450000 ≤ cG * (cG * w450000) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * w450000), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y w045498 Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, w513058, w391106, _⟩ w698452 t1 t2 hB => ?_⟩
  have w396367 := w472612 (p := p) (c := cG) hk
  generalize cG * (cG * w450000) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, w080042⟩ := red p e eg (by omega)
  obtain ⟨n1, w570428⟩ := w042884 p e eg (by omega)
  replace w165869 := w165869 p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, w085608, f1, f2, w207706⟩, w055576, w942977⟩ := good p e.toLoc (congrArg w837581.tow681938 eg) (by omega) Λ b ϱ B w698452 t1 t2 hB
  have hb : b ∈ w476069.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := w698452
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (w665324 le_rfl le_top a) (w476069.w202949 (w476069.w553200 _ trivial trivial))) (w665324 le_rfl le_top a')
  obtain ⟨Q, y⟩ := w045498.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨w665324 le_top le_rfl a, k, w665324 le_top le_rfl c, k', w665324 le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (w476069.w740360 (e.v224196 (by omega)) (w790433 σ hW).1 i k))
  obtain ⟨h'', w246276, s1⟩ := w045498.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, w535527, w568829⟩ := w274544 (w381248 hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := w739387 p e eg (by omega) Λ Q h'' b h w246276 (s1.symm.trans s2) hΛ ⟨k, w535527, w568829⟩
  obtain ⟨w, hw, w942977⟩ := w942977 (c * (B + 1))
  obtain ⟨z, w652651, w007793, w001209⟩ := w942977 _ hΛ s2 ⟨k, w665324 le_top le_rfl w535527, w568829⟩
  have w586492 : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', w959505, w770535, on, fg⟩ := w371900 p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) w652651 (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ w586492.ne', Real.rpow_neg_one]; exact w007793 i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ w586492]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ w586492]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have w251394 := w493476 σ t1.1
  have w924294 := w493476 σ on.2.2.2.2.1
  have w347106 := ((w493476 σ hΛ).map e.K.subtype.mapMatrix).mul (w713754 w652651)
  have w042989 : w801853 e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((w801853.v376620 (w251394.mul (w493476 σ hw.1)) w347106 (by rw [← Matrix.mul_assoc]; exact w001209)).trans (w801853.v376620 w924294 w347106 fg).symm).trans
      ⟨w924294, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have w459039 : ∀ η ∈ e.w611110, ∀ c x h, w588642 (Z.v475459 η) c x h → w801853 e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (w080042 _ _ _ _ az).2.2.2.2 η m c x h a
    w801853.trans ⟨isUnit_of_mul_isUnit_left (d ▸ w042989.u), k, w493476 σ a, b, d⟩ w042989.symm
  have w539961 : ∀ n : ℕ, γ ^ n ∈ e.w611110 ∧ γ ^ n ∈ w784683 D p 3 := fun n => by
    have : γ ^ n ∈ w784683 D p 3 := Nat.rec (pow_zero γ ▸ K.w932978) (fun n ih => pow_succ γ n ▸ K.w459576 ih w513058) n
    exact ⟨w892388 this, this⟩
  have it : ∀ n : ℕ, ∃ Q', w773707 (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.v475459 (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := w246276
      exact ⟨Q, w801728 a, by rw [pow_zero, w560685]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have w456038 := w165869 1
      rw [pow_one] at w456038
      obtain ⟨Q'', a3⟩ := (w456038 Q').1 _ _ _ a2
      refine ⟨Q'', ((w165869 n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← w734951]
      exact w045498.w391106 _ _ _ _ _ _ a' (((w456038 P).2 _ w391106).2.1 _ (w539961 n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨w959505, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, w042989.u, L.w954675.mul ((w951185 σ ℂ).w667625 on.2.2.2.2.1).2 (w883293 Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp w210497 => ?_, Nat.mul_pos w085608 hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans w396367, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le w586492 (Nat.cast_le.2 (by omega)))
  · have h1 := w045498.uniq _ _ _ _ _ _ _ (w045498.hk _ _ _ _ η pp.1.1 y) (w045498.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j w210497 (w271229 w251394 w210497 pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ w770535).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ w770535).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (w080042 _ _ _ _ az).1 η pp.1.1
    have h3 := (w570282 (μ := e.μ) σ hw w210497.2 (RingHom.id ℂ)).left w251394
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (w393052 w251394).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((w459039 η pp.1.1 _ _ _ a').trans h3).trans (w042989.left ((w493476 σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.v099498 j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have w624511 := w207706.v480059 (cG * i)
    have w823203 := w582638 w251394 w055576 (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at w823203
    rw [← mul_assoc] at w624511
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := w045498.uniq _ _ _ _ _ _ _ (w045498.hk _ _ _ _ _ (w539961 n).1 y) a' ((n1 _ _ (w570428 _ _ _ m0).1).2.2.1 _ (w539961 n).1) w624511
    obtain ⟨Z', w617143⟩ := (w165869 n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ w770535).2.2.1 _ (w539961 n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((w165869 n Q).2 _ a).1 _ _ w617143).2.2 w770535))
    obtain ⟨c', x', h', a1⟩ := (w080042 _ _ _ _ az).1 _ (w539961 n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, w573261, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := w617143
    have h3 := (w570282 (μ := e.μ) σ hw w823203 (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left w251394
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (w393052 w251394).1, Matrix.one_mul] at h3
    have h5 := ((w459039 1 gi.1 _ _ _ (by rw [w560685]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((w459039 _ (w539961 n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, w694113, w033666, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have w042049 : 3 < p := by omega
    obtain ⟨u'', w198964, w831371⟩ := w822040 p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := w773678 hp.out w042049 fun M l => w206640.2 fun q =>
      (w206640.1 (w573261 M l.1 l.2.2) q).symm.trans (w206640.1 (w831371 M l.1 l.2.2) q)
    have w574061 : w342685 p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [w439922, Matrix.mul_assoc, ← show Z'.a = w342685 p α₂ * (u' * Z.a) from e2, w033666, ← Matrix.mul_assoc, K.w753809 k₁, Matrix.one_mul]
      rfl
    have w986091 := K.w459576 w198964 w959505
    obtain ⟨γ₀, w702372, w727708⟩ := K.w728312 (K.w138600 (K.w991288 k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.w915672 w042049) (by
      rw [← Matrix.mul_one (w342685 p _), ← K.w282462 w042049 w986091.1, ← Matrix.mul_assoc, w574061]
      exact K.w459576 (K.w459576 w959505 (w539961 n).2) (K.w520097 w042049 w986091))
    have w586233 : Z.y = v089970 γ₀ y' := by
      rw [← K.w149260, ← w727708, w354353, ← show Z'.y = w933418.v159054 α₂ y' from e1, w694113, ← w354353, K.w840396 k₁, w221738]
      rfl
    refine ⟨fun N => γ₀.1 * u N, w342685 p (w430843 γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, w702372, w586233, fun _ _ i j => by simp⟩), fun M a a' => w206640.2 fun q => ?_,
      by rw [← w727708, Matrix.mul_assoc, w574061]⟩
    rw [show w933418.w277309 (γ₀.1 * u M) = w430843 γ₀ * w933418.w277309 (u M) from w418333 _ _, w439922]
    exact (w238908 (norm_nonneg _)).w040872 (w206640.1 (w573261 M a a') q) (norm_nonneg _) (K.w719297 _) w573261.int

end w581521.w380013
