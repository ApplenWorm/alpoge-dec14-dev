import P.M42851
import P.M77099

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.M
open MvPowerSeries w581521.w380013 w581521.w380013.w442963 w581521.w380013.w559729 w581521.L Matrix Ideal.Quotient Topology
open Filter hiding mk map_map

theorem w546177 {R B : Type} [CommRing R] [CommRing B] {f f' : R →+* B} (u : Rˣ) (h : f u = f' u) : f u⁻¹.1 = f' u⁻¹.1 :=
  (u.isUnit.map f).mul_left_cancel (by rw [← map_mul, h, ← map_mul, u.mul_inv, map_one, map_one])
open Polynomial in
theorem w038279 {O R : Type} [CommRing O] [IsDomain O] [CharZero O] [CommRing R] [IsDomain R] {o : O →+* R} (i : ∀ a, o a = 0 → a = 0)
    {a : O} (h : IsIntegral ℤ a) (d : Derivation ℤ R R) : d (o a) = 0 := by
  have e : ∀ P : ℤ[X], aeval (o a) P = o (aeval a P) := aeval_algHom_apply o.toIntAlgHom a
  have := d.map_aeval (minpoly ℤ a) (o a)
  rw [e, e, minpoly.aeval, map_zero, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left fun z => (degree_derivative_lt (minpoly.ne_zero h)).not_ge
    (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (mt derivative_eq_zero.1 (minpoly.natDegree_pos h).ne') (i _ z))

variable {D : w063846} {w915899 : D.v410370} {s : w681938} {K : IntermediateField ℚ ℂ} {N : ℕ} {g : w933418.w132440 w915899 s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ : g.R →+* w413510 σ} {Y G : w427199 s.s.N (w413510 σ)} {W : w295602 s.s.N (w413510 σ)} {x : g.R →+* ℂ} {η : w413510 σ →+* w413510 τ} {Λ : w476069.v574918 s.l}
section
variable {B B' : Type} [CommRing B] [CommRing B'] (j : ℂ →+* B) {q q' Y : w427199 s.s.N B} {Z W : w295602 s.s.N B}
theorem w727282 (a : w135607 s.H s.μ Λ Z) (f : B →+* B') : w135607 s.H s.μ Λ (f ∘ Z) := fun i e => a i fun z => e ((congrArg f z).trans (map_zero f))
theorem w369816 (a : w135607 s.H s.μ Λ Z) : w135607 s.H s.μ ⊤ (-Z) := fun i e => ⟨(a i (neg_ne_zero.1 e)).1, trivial⟩
theorem w906533 : w925180 s.H s.μ (1 : w427199 s.s.N B) := fun _ _ l => one_apply_ne fun e => l.ne (e ▸ rfl)
theorem w928654 (a : w954675 s.H.L q) (e : q * q' = 1) (Z : w295602 s.s.N B) : ex s.H (q *ᵥ Z) = q * ex s.H Z * q' := by
  simp only [ex, a.w819044 e, mul_add, add_mul, mul_one, e, sq, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc q' q, mul_eq_one_comm.1 e, one_mul]
include j
theorem w240020 (a : w231902 s.H ⊤ q) (f : w925180 s.H s.μ q) (l : w135607 s.H s.μ ⊤ Z) (h : w925180 s.H s.μ (q * ex s.H Z)) : Z = 0 :=
  ((w113447 j).w641148 a ((w113447 j).w814055 a f)).unique ⟨l, h⟩ ⟨fun _ e => (e rfl).elim, by simpa [ex, w611040] using f⟩
theorem w731930 (a : w231902 s.H ⊤ q) (f : w925180 s.H s.μ q) (l : w135607 s.H s.μ Λ Z) (l' : w135607 s.H s.μ ⊤ W) (h : w925180 s.H s.μ (Y * ex s.H W))
    (h' : w925180 s.H s.μ (ex s.H (-Z) * q * ex s.H W)) : w925180 s.H s.μ (Y * ex s.H (q⁻¹ *ᵥ Z)) := by
  have e := nonsing_inv_mul _ (w433939 a)
  rw [w928654 (w860305 a).1.2 e, ← mul_assoc]
  refine w318516 (w304167 h' (w433939 (w939312 (w939312 ((w113447 j).w107602 (w369816 l)) a) ((w113447 j).w107602 l'))).isRegular ?_) f
  simp only [mul_assoc]
  rwa [← mul_assoc (ex s.H Z), mul_eq_one_comm.1 ((w113447 j).w881410 l), one_mul, ← mul_assoc _ q, e, one_mul]
theorem w207706 {c : w427199 s.s.N ℂ} (h : w925180 s.H s.μ (ex s.H (-Z) * c.map j * ex s.H W)) (f : B →+* B') {j' : ℂ →+* B'}
    (e : ∀ c, f (j c) = j' c) : w925180 s.H s.μ (ex s.H (-(f ∘ Z)) * c.map j' * ex s.H (f ∘ W)) := by
  have := w384863 h f
  rwa [Matrix.map_mul, Matrix.map_mul, (w113447 (s := s) j).w477719, (w113447 (s := s) j).w477719, map_map, show f ∘ j = j' from funext e,
    show f ∘ (-Z) = -(f ∘ Z) from funext fun _ => map_neg f _] at this
end
omit [Fintype σ] in
theorem w869261 (h : IsUnit (G.map constantCoeff)) : IsUnit G := (isUnit_iff_isUnit_det _).2
  (isUnit_iff_constantCoeff.2 (RingHom.map_det constantCoeff G ▸ (isUnit_iff_isUnit_det _).1 h))
omit [Fintype σ] in
theorem v382616 (a : w231902 s.H ⊤ G) (f : w925180 s.H s.μ (G.map constantCoeff)) :
    ∃ W, (w135607 s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧ w925180 s.H s.μ (G * ex s.H W) := by
  obtain ⟨W, ⟨l, h⟩, -⟩ := (w113447 C).w641148 a (w869261 (by rw [w745825]; exact (w113447 (.id ℂ)).w814055 (w179757 a _) f))
  refine ⟨W, ⟨l, congrFun (w240020 (Z := constantCoeff ∘ W) (.id ℂ) (w179757 a _) f (w727282 l _) ?_)⟩, h⟩
  rw [← (w113447 (s := s) C).w477719, ← Matrix.map_mul]; exact w384863 h _
omit [Fintype σ] in
theorem w126669 (δ : Derivation ℂ (w413510 σ) (w413510 σ)) (v : w295602 s.s.N (w413510 σ)) : (ad s.H.L _ v).map δ = ad s.H.L _ (δ ∘ v) :=
  Matrix.ext fun i j => by simp [w158843, mul_comm]
theorem w365289 (y : Y.map constantCoeff = 1) (e : w363707 g (w664255 σ) ψ Y) : w231902 s.H ⊤ Y := by
  refine ⟨⟨w869261 (y ▸ isUnit_one), LinearMap.congr_fun ((Pi.basisFun (w413510 σ) _).ext (f₁ := .mulLeft _ Y ∘ₗ w447472 s.H.L _)
    (f₂ := .mulRight _ Y ∘ₗ w447472 s.H.L _ ∘ₗ Y.mulVecLin) fun i => ?_)⟩, fun _ _ _ => trivial⟩
  unfold w363707 at e
  generalize hω : (∑ j, w664255 σ (ψ (g.t j)) • fun c => ψ (g.A j c)) = ω at e
  rw [Pi.basisFun_apply]
  refine sub_eq_zero.1 (w035104 (Y := Y * ad s.H.L _ (Pi.single i 1) - ad s.H.L _ (Y *ᵥ Pi.single i 1) * Y) (c := 0)
    (w925014 (v := ω) fun c => ?_) (fun _ => ?_) ?_)
  · rw [← hω, Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (w648803 _)
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, ← w600122, ← w600122, ← w045393, y]; simp
  · rw [Matrix.map_sub _ (map_sub _), w759003, w759003, w126669, w126669, show w664255 σ ∘ (Y *ᵥ Pi.single i 1) = Y.map (w664255 σ) *ᵥ Pi.single i 1 by
      rw [mulVec_single_one, mulVec_single_one]; rfl, show w664255 σ ∘ Pi.single i 1 = 0 from funext fun k => by
      simp [Pi.single_apply, apply_ite (w664255 σ)], e, ← mulVec_mulVec, w343292, w611040, zero_smul]
    noncomm_ring
variable (x ψ W) in
def w418122 : Prop := ((∀ r, constantCoeff (ψ r) = x r) ∧ ∀ a, ψ (g.o a) = C (x (g.o a))) ∧ (w135607 s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧
  ∃ Y : w427199 s.s.N (w413510 σ), Y.map constantCoeff = 1 ∧ w925180 s.H s.μ (Y * ex s.H W) ∧ ∀ δ, w363707 g δ ψ Y
theorem w418122.map (h : w418122 ψ W x) (l : w024037 η) : w418122 (η.comp ψ) (η ∘ W) x := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  refine ⟨⟨fun r => (l.2 _).trans (a.1 r), fun c => (congrArg η (a.2 c)).trans (l.1 _)⟩, ⟨w727282 b.1 η, fun i => (l.2 _).trans (b.2 i)⟩,
    Y.map η, (Matrix.ext fun _ _ => l.2 _).trans y, ?_, w275220 (fun _ => e _) l⟩
  rw [← (w113447 (s := s) C).w477719, ← Matrix.map_mul]; exact w384863 f η
theorem w418122.v224196 (h : w418122 ψ W x) : (∀ r, ψ r - C (x r) ∈ w165267 σ ℂ ^ 2) ↔ ∀ i, W i ∈ w165267 σ ℂ ^ 2 := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  have h1 : ∀ r, ψ r - (C.comp x) r ∈ w165267 σ ℂ ^ 1 := fun r => (pow_one (w165267 σ ℂ)).ge (w424625.2 (by simp [a.1]))
  have w223984 : Y - 1 ∈ (w165267 σ ℂ ^ 1).matrix _ := (pow_one (w165267 σ ℂ)).symm ▸ w765755 (y.trans w189104.symm)
  have e1 : w363707 g (w664255 σ) (C.comp x) 1 := Matrix.ext fun i j => by
    simp [show ∀ c, w664255 σ (C c) = 0 from (w664255 σ).map_algebraMap, w611040, one_apply, apply_ite (w664255 σ)]
  replace f := w384863 f (mk (w165267 σ ℂ ^ 2))
  rw [Matrix.map_mul, (w113447 (s := s) C).w477719] at f
  refine ⟨fun h i => eq_zero_iff_mem.1 (congrFun (w240020 ((mk _).comp C) w835229 w906533 (w727282 b.1 _) ?_) i), fun h =>
    (v791119 one_ne_zero a.2 h1 y w223984 (e _) e1 fun i j l => ?_).1⟩
  · rwa [← (mk (w165267 σ ℂ ^ 2)).mapMatrix.map_one, show (mk _).mapMatrix 1 = Y.map (mk (w165267 σ ℂ ^ 2)) from Matrix.ext fun i j =>
      (Ideal.Quotient.eq.2 ((sub_add_cancel (Y - 1) _ ▸ add_mem (w938564 one_ne_zero h1 y w223984 (e _) e1) (w925014 fun c => by
        rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)) :) i j)).symm]
  · rw [show mk _ ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (h i)] at f
    simpa [ex, w611040, w906533 i j l] using f i j l
theorem v003294 (h : ∀ a, x (g.o a) = (a : K)) (w : w135607 s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) : ∃ ψ, w418122 ψ W x := by
  obtain ⟨ψ, a, b⟩ := w875677 g.w368920 (g := C.comp x) w619158 (MvPolynomial.eval₂Hom (C.comp (x.comp g.o)) fun i => C (x (g.t i)) + X i)
    (MvPolynomial.ringHom_ext (by simp) fun i => by simp [eq_zero_iff_mem.2 (w598701 (A := ℂ) i)])
  have o : ∀ c, ψ (g.o c) = C (x (g.o c)) := fun c => by simpa using a (.C c)
  have t : ∀ i, ψ (g.t i) = C (x (g.t i)) + X i := fun i => by simpa using a (.X i)
  have := g.dom
  have d : ∀ i r, pderiv i (ψ r) = ψ (g.d i r) := fun i r => sub_eq_zero.1 (w195446 g.w368920 (g := ψ) (δ := .mk'
    (fun r => pderiv i (ψ r) - ψ (g.d i r)) fun a b => by simp only [map_add]; ring) (fun a b => by simp; ring) (fun P => by
      refine sub_eq_zero.2 ?_
      induction P using MvPolynomial.induction_on with
      | C c => simp [o, w038279 (o := g.o) (fun a z => by simpa [z] using (h a).symm) (NumberField.RingOfIntegers.isIntegral c)]
      | add p q u v => simp only [map_add, u, v]
      | mul_X p j u =>
        simp only [map_mul, Derivation.leibniz, u, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X', g.dt]
        simp [t, pderiv_X, Pi.single_apply, apply_ite ψ, eq_comm]) r)
  obtain ⟨Y, y, e⟩ := flat (A := fun i => ad s.H.L _ (ψ ∘ g.A i)) fun i j => by
    rw [w126669, w126669, ← w550753, ← w343292, w600122, w045393, s.hH.2.1]
    exact congrArg _ (funext fun c => by simp only [Pi.sub_apply, Function.comp_apply, d, ← map_sub, g.w642268])
  have e' := w003374 (g := g) (ψ := ψ) fun i => (e i).trans (by simp [d, g.dt, apply_ite ψ]; rfl)
  obtain ⟨U, u, f⟩ := v382616 (w365289 y (e' _)) (y ▸ w906533)
  have F : w418122 ψ U x := ⟨⟨fun r => by simpa [sub_eq_zero] using w424625.1 (b r), o⟩, u, Y, y, f, e'⟩
  have lo : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → ∃ k, (s.s.low k).1 = i := fun i l => ⟨s.s.low.symm ⟨i, Fin.ext (by
    have := s.hH.2.2 i; change (s.s.w i : ℕ) = 0; omega)⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨φ, p, -, q⟩ := v308409 (G := fun k => U (s.s.low k).1) (fun _ => u.2 _) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v z => by
    obtain ⟨η, l⟩ := w891403 v
    have := (F.map l.1).v224196.2 fun i => by_contra fun n => by
      obtain ⟨k, rfl⟩ := lo i (w727282 u.1 η i fun e => n (e ▸ zero_mem _)).1
      exact n (by simpa [u.2] using l.v224196 z k)
    exact funext fun k => w051857 (k := 1) (by simpa [t, l.1.1, l.2] using this (g.t k)))
  obtain ⟨η, l, r⟩ := w036300 (b := fun k => W (s.s.low k).1) fun _ => w.2 _
  refine ⟨_, (congrArg (w418122 _ · x) (funext fun i => by_contra fun n => ?_)).mp (F.map (l.comp p))⟩
  obtain ⟨k, rfl⟩ := lo i ((ne_or_eq (W i) 0).elim (fun e => (w.1 i e).1) fun e => (w727282 u.1 _ i (e ▸ n)).1)
  exact n ((congrArg η (q k)).trans (r k))

variable {y : w295602 D.n ℝ} {E : w196953 s D} {w : ℂ → w295602 D.n ℝ} {Z : w295602 s.s.N ℂ} {q : w427199 s.s.N ℂ}
theorem w754461 (w387437 : w314186) (h : g.w662836 x y E) (a : w231902 s.H ⊤ q) (f : w925180 s.H s.μ q) {ψ : g.R →+* w413510 Unit} {W} (F : w418122 ψ W x)
    (l : w135607 s.H s.μ Λ Z) (k : w925180 s.H s.μ (ex s.H (-fun i => X () * C (Z i)) * q.map C * ex s.H W)) (n : w433119 s (q * E) Z w) (j) :
    w169058 (fun z => w810138.F.v343061 (w915899.θ 3) g.i (w z) j) (ψ (g.f j)) := by
  have e := nonsing_inv_mul _ (w433939 a)
  obtain ⟨ψ', a1, a2, a3, w560602⟩ := w673130 w387437 D w915899 s K N g x y E (q⁻¹ *ᵥ Z) w h ⟨by
    have := congrArg (q⁻¹ * · * q) n.1
    simpa only [w954675.w819044 (w860305 a).1.2 e, pow_three, mul_assoc, mul_nonsing_inv_cancel_left _ _ (w433939 a), zero_mul, mul_zero]
      using this, n.2.mono fun z m => by
    have := w106151.1 ((w387437 D s _ _ (w106151.2 m)).2.1 _ (w860305 a).1 (v165967 f (w433939 a)))
    rw [v071449, ← mulVec_smul, ← mulVec_neg, w928654 (w860305 a).1.2 e, Matrix.mul_assoc, Matrix.mul_assoc]
    exact this⟩
  obtain ⟨b, c, Y, y, u, v⟩ := F
  have := w731930 C (w179757 a C) (w384863 f C) (fun i e => l i fun z => e (by rw [z, map_zero, mul_zero])) c.1 u k
  rw [← w769529 (w433939 a), show (fun i => X () * C (Z i)) = (X () : w413510 Unit) • C ∘ Z from rfl, mulVec_smul, w045393] at this
  rw [w068744 D w915899 s K N g ψ ψ' _ (fun r => (b.1 r).trans (a1 r).symm) (fun r => (b.2 r).trans (a2 r).symm) ⟨Y, y, this, v (pderiv ())⟩ a3]
  exact w560602 j
theorem w918732 (w387437 : w314186) : w476440 := fun D w915899 s K N g x y E Λ q c n δ h a f hk w738747 e => by
  classical
  replace a : w231902 s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  obtain ⟨-, w079641, w166225, w285968, -⟩ := w387437 D s E y (w009536 h)
  obtain ⟨c', a', f', e'⟩ : ∃ c', w231902 s.H ⊤ c' ∧ w925180 s.H s.μ c' ∧ c' * c = 1 := by
    obtain ⟨β, -, b, -⟩ := hk.2.2
    have k : E * w933418.v083616 β * w933418.v083616 δ = E := by
      rw [Matrix.mul_assoc, show w933418.v083616 β * w933418.v083616 δ = 1 from (map_mul (Rat.castHom ℂ).mapMatrix β δ).symm.trans (b ▸ map_one _),
        Matrix.mul_one]
    obtain ⟨c', a', f', e'⟩ := w166225 _ (w738747 ▸ w285968 n δ _ hk k :)
    obtain ⟨S, r⟩ := w569985 (w009536 h)
    exact ⟨c', ⟨a', fun _ _ _ => trivial⟩, f', by
      rw [← mul_one (c' * c), ← r, ← Matrix.mul_assoc, Matrix.mul_assoc c', ← e, ← Matrix.mul_assoc c']
      exact congrArg (· * S) ((congrArg (fun F : w196953 s D => (F * w933418.v083616 δ : w196953 s D)) e'.symm).trans k)⟩
  let ε : _ ≃ Fin (v231836 s Λ) := Finite.equivFin {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
  obtain ⟨Z, z, z0, w617143, w020316⟩ : ∃ Z : w295602 s.s.N (w413510 (Fin (v231836 s Λ))), w135607 s.H s.μ Λ Z ∧ (∀ i, constantCoeff (Z i) = 0) ∧
      (∀ k, Z (ε.symm k).1 = X k) ∧ ∀ v η, w670450 v η → ∃ V, w135607 s.H s.μ Λ V ∧ η ∘ Z = fun i => X () * C (V i) :=
    ⟨fun i => if m : _ then X (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), fun i => by
      dsimp only; split_ifs <;> simp, fun k => (dite_eq_left (ε.symm k).2).trans (congrArg X (ε.apply_symm_apply k)), fun v η l =>
      ⟨fun i => if m : _ then v (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), funext fun i => by
        dsimp only [Function.comp_apply]; split_ifs <;> simp [l.2]⟩⟩
  have cl := fun {Z : w295602 s.s.N (w413510 (Fin (v231836 s Λ)))} {q : w427199 s.s.N ℂ} (l : w135607 s.H s.μ ⊤ (-Z)) (z : ∀ i, constantCoeff (Z i) = 0)
    (a : w231902 s.H ⊤ q) (f : w925180 s.H s.μ q) => v382616 (w939312 ((w113447 C).w107602 l) (w179757 a C)) (by
      rwa [Matrix.map_mul, w688609 fun i => by simp [z], one_mul])
  obtain ⟨W, w, k⟩ := cl (w369816 z) z0 a f
  obtain ⟨W', w', k'⟩ := cl (w369816 w.1) w.2 a' f'
  have n := (w113447 C).w881410 w.1
  obtain ⟨ψ, F⟩ := v003294 ((g.all x).1 ⟨_, _, h⟩) w
  obtain ⟨ψ', F'⟩ := v003294 ((g.all x).1 ⟨_, _, h⟩) w'
  obtain ⟨I, i⟩ := w581994 (M := v957874 (ψ ∘ g.f)) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v o => by
    obtain ⟨η, l⟩ := w891403 v
    obtain ⟨u, u1, w780697⟩ := g.eta
    have G := F.map l.1
    have t : Subring.closure (Set.range g.o ∪ Set.range g.f) ≤ ((mk (w165267 Unit ℂ ^ 2)).comp (η.comp ψ)).eqLocus ((mk _).comp (C.comp x)) :=
      Subring.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 fun c => congrArg (mk _) (G.1.2 c))
        (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.2 (F.1.1 (g.f j) ▸ l.v224196 o j :)))
    have r := w207706 C (w207706 C k η l.1.1) (mk (w165267 Unit ℂ ^ 2)) (j' := (mk _).comp C) fun _ => rfl
    rw [show mk _ ∘ η ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (G.v224196.1 (w294663 w780697 (g' := C.comp x) (RingHom.ext fun r =>
      (Subring.closure_le (t := RingHom.eqLocus _ _)).2 (Set.insert_subset (w546177 u (t u1))
        (Subring.subset_closure.trans t)) r.2) fun r => w424625.2 (by rw [map_sub, G.1.1]; exact sub_self _)) i),
      show ex s.H 0 = 1 by simp [ex, w611040], mul_one] at r
    have := w240020 ((mk (w165267 Unit ℂ ^ 2)).comp C) w835229 w906533 (w369816 (w727282 (w727282 z η) (mk _)))
      (by rw [one_mul]; exact w304167 (w384863 f _) (w433939 (w179757 a _)).isRegular r)
    refine funext fun k => w051857 (k := 1) ?_
    rw [pow_one, ← l.2, ← w617143]
    exact eq_zero_iff_mem.1 (neg_eq_zero.1 (congrFun this (ε.symm k).1)))
  obtain ⟨φ, p, -, r⟩ := v308409 (G := fun i => ψ (g.f (I i)) - C (x (g.f (I i)))) (by simp [F.1.1]) (by
    convert i; ext; simp [← w964116])
  refine ⟨I, φ.comp ψ, φ.comp ψ', φ ∘ W, φ ∘ W', φ ∘ Z, ⟨(F.map p).1, (F.map p).2.1, (F.map p).2.2⟩,
    ⟨(F'.map p).1, (F'.map p).2.1, (F'.map p).2.2⟩, fun i => eq_add_of_sub_eq' (by rw [← r, map_sub, p.1]; rfl), w727282 z φ,
    fun v v' o => ?_, w207706 C k φ p.1, w207706 C ?_ φ p.1, fun R m => ?_⟩
  · refine mulVec_injective_of_isUnit (.of_mul_eq_one_right _ ((p.v957874 _).symm.trans ((congrArg v957874 (funext r)).trans w769093)))
      (funext fun k => ?_)
    simpa [mulVec, dotProduct, ← w617143 k] using congrFun o (ε.symm k).1
  · have u : ex s.H (-W') * c.map C * ex s.H W * (ex s.H (-W) * c'.map C * ex s.H W') = 1 := by
      simp only [mul_assoc]
      rw [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (c.map C), ← Matrix.map_mul, mul_eq_one_comm.1 e',
        Matrix.map_one _ (map_zero _) (map_one _), one_mul, (w113447 C).w881410 w'.1]
    exact inv_eq_left_inv u ▸ v165967 k' (isUnit_det_of_left_inverse u)
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (MvPolynomial.aeval _).toRingHom)
    (g := φ.comp (MvPolynomial.eval₂Hom C (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)))) (fun c => by simp [p.1]; rfl)
    (by rintro (j | j) <;> simp)) R).trans ((congrArg φ (v094498 fun v η l => ?_)).trans (map_zero φ))
  obtain ⟨V, v1, v2⟩ := w020316 v η l
  obtain ⟨w, b⟩ := ((w387437 D s _ y (w079641 q a.1 f)).2.2.2.2 V (by rw [pow_three]; exact (w113447 (.id ℂ)).w881442 v1 v1 v1)).1
  have t := w754461 w387437 h a f (F.map l.1) v1 (v2 ▸ w207706 C k η l.1.1) b
  have t' := w754461 w387437 h (w939312 a a') (w318516 f f') (F'.map l.1) v1 (w := fun z => w933418.v159054 δ (w z)) (v2 ▸ w207706 C (by
    have := w318516 k k'
    simp only [mul_assoc] at this
    rwa [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (q.map C), ← Matrix.map_mul, ← mul_assoc] at this) η l.1.1)
    ⟨b.1, b.2.mono fun z m => w106151.1 ((w387437 D s _ _ (w106151.2 m)).2.2.2.1 _ δ _ hk (by
      simp only [Matrix.mul_assoc]; rw [e, ← Matrix.mul_assoc c', e', Matrix.one_mul]; rfl))⟩
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := η.comp _) (g := T.comp (MvPolynomial.eval₂Hom v015092
    (Sum.elim (fun j => ⟨_, (t j).1⟩) fun j => ⟨_, (t' j).1⟩))) (fun c => by simp [w244862, l.1.1]; rfl) ?_) R).trans
    ((v278325.2 ((m V w v1 b).mono fun z m => (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (ev z).comp _)
      (g := MvPolynomial.eval _) (fun c => by simp; rfl) (by rintro (j | j) <;> simp <;> rfl)) R).trans
        (Set.mem_ofPred_eq.mp m))).trans (map_zero T))
  rintro (j | j)
  exacts [by simpa using (w587845 (t j)).symm, by simpa using (w587845 (t' j)).symm]

end w581521.w438664.M
