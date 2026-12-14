import P.M70687
import P.M38479
import P.M98117

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w474055
open Matrix w380013 w380013.w559729 w570399
open w692049 (w555103)
open Lie (v298013)
open w476069 (G T)
open w476069.w413174 (w147120)

variable {n l m m' p c : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {g g' k P P' P'' : w427199 n A} {φ : A →+* A}
theorem w141970 (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem w814493 (a : v298013 H.L g) (b : v298013 H.L g') : v298013 H.L (g * g') := (w939312 (w743603.2 a) (w743603.2 b)).1
theorem w472369 (a : v298013 H.L g) : v298013 H.L g⁻¹ := (w860305 (w743603.2 a)).1
theorem tor (γ : w476069.v011509.w112899 H A) (a : v298013 H.L g) (h : ∀ i j, g i j ≠ 0 → H.wt i = H.wt j) : g ∈ T H ⊤ :=
  γ.tor a.2 (mul_nonsing_inv _ (w141970 a.1)) (fun i j e => by_contra fun z => e (sub_eq_zero.2 (h i j z))) fun _ => trivial
theorem w826329 {d : Fin n → A} (i j) (h : diagonal d i j ≠ 0) : H.wt i = H.wt j := by_contra fun e => h (diagonal_apply_ne _ fun z => e (z ▸ rfl))
theorem w430027 {f : A →+* B} (i : Function.Injective f) (h : L.w954675 H.L (g.map f)) : L.w954675 H.L g := fun x => Matrix.map_injective i (by
  simpa only [Matrix.map_mul, ← w600122, w045393] using h (f ∘ x))
theorem w545402 {I : Ideal A} : w476069.w095252 I g g' ↔ g.map (Ideal.Quotient.mk I) = g'.map (Ideal.Quotient.mk I) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem w823280 (f : A →+* B) : (1 : w427199 n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem w127460 (f : A →+* B) [IsLocalHom f] (s : Function.Surjective f) (h2 : IsUnit (2 : A)) :
    G H Λ (⊤ : Subring B) ≤ (G H Λ (⊤ : Subring A)).map f.mapMatrix :=
  sup_le (w476069.w935568 fun ν u _ _ => by
    obtain ⟨a, e⟩ := s u
    exact ⟨_, w476069.w202949 (w476069.w553200 ν (u := (isUnit_of_map_unit f a (e ▸ u.isUnit)).unit) trivial trivial),
      (w476069.w956639 f ν _).trans (congrArg _ (Units.ext e))⟩) (w476069.w185369 fun i a b r _ => by
    obtain ⟨r, rfl⟩ := s r
    exact ⟨_, w476069.w808477 a b trivial, w476069.w124579 f h2 i r⟩)
theorem w699913 {S S' : Subring A} (a : g ∈ T H S) (b : g' ∈ T H S') : g * g' = g' * g := by
  obtain ⟨_, rfl⟩ := w476069.w358790 a
  obtain ⟨_, rfl⟩ := w476069.w358790 b
  exact commute_diagonal _ _
theorem w885129 (d : Fin n → A) : w925180 H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem w051461 (h : w697109 φ P P' g) (k : w697109 φ P' P'' g') : w697109 φ P P'' (g' * g) := by
  rw [w697109, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem w832757 (u : g * g' = 1) (h : w697109 φ P P' g) : w697109 φ P' P g' := by
  rw [w697109, ← mul_one (_ * P'), ← u, mul_assoc, ← mul_assoc P', h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 u,
    w823280, one_mul]
theorem w401899 (σ : w476069.Std H) {i} (h : H.wt i ≠ 0) : ∃ j, H.wt j = 0 := by
  obtain ⟨a, -⟩ := Function.ne_iff.1 h
  obtain ⟨j, e⟩ := Finset.card_pos.1 (σ.rank.symm ▸ a.pos)
  exact ⟨j, (Finset.mem_filter.1 e).2⟩

section
variable {F : Type} [Field F] {O : ValuationSubring F} {s : w427199 n F}
theorem w224873 (κ : w313887 H c) (u : IsUnit (c.factorial : O)) (lb : ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → ∃ b ∈ O, b * (η i i - 1) = 1) →
      ∀ g ∈ G H ⊤ (⊤ : Subring F), ∀ k ∈ G H ⊤ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, (t * g) i j ∈ O ∧ (t * g)⁻¹ i j ∈ O)
    (hs : s ∈ G H ⊤ ⊤) {x : w427199 n O} (a : v298013 H.L x) {d : Fin n → O} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1))
    (e : (diagonal d).map O.subtype * s = s * x.map O.subtype) :
    ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H ⊤ (⊤ : Subring O), k.map O.subtype = t * s ∧ diagonal d * k = k * x := by
  obtain ⟨γ, δ⟩ := κ.w858857 F (w569781 u O.subtype)
  have as := γ.w667625 hs
  have w277076 : (diagonal d).map O.subtype ∈ T H ⊤ := tor δ (by
    rw [← mul_nonsing_inv_cancel_right s (Matrix.map _ _) (w141970 as.1), e]; exact w814493 (w814493 as (w468587 a _)) (w472369 as)) (by
    rw [diagonal_map (map_zero _)]; exact w826329)
  have w915862 := κ.loc O u x a F O.subtype (by
    rw [← nonsing_inv_mul_cancel_left s (Matrix.map _ _) (w141970 as.1), ← e]; exact mul_mem (w790433 γ.tow161820 hs) (mul_mem (w476069.w202949 w277076) hs))
  obtain ⟨t, ht, h⟩ := lb _ w277076 (fun i z => let ⟨b, w⟩ := (v i z).exists_left_inv
    ⟨b, b.2, by simpa using congrArg O.subtype w⟩) s hs _ (w147120 O.subtype (κ.w858857 O u).1.two (fun a _ => a.2) w915862) e
  have w055576 := mul_mem (w476069.w202949 ht) hs
  have w156992 := γ.w667625 w055576
  have i := O.subtype_injective
  refine ⟨t, ht, of fun i j => ⟨_, (h i j).1⟩, κ.loc O u _ ⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse
    (B := of fun i j => ⟨_, (h i j).2⟩) (Matrix.map_injective i ?_)), w430027 i w156992.2⟩ F O.subtype w055576, rfl, Matrix.map_injective i ?_⟩
  · exact Matrix.map_mul.trans ((mul_nonsing_inv _ (w141970 w156992.1)).trans (w823280 _).symm)
  · refine Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)
    change _ * (t * s) = t * s * _
    rw [← mul_assoc, w699913 w277076 ht, mul_assoc, e, mul_assoc]
end
theorem w732096 [IsLocalRing A] [IsDomain B] (κ : w313887 H c) (u : IsUnit (c.factorial : A)) {I : Ideal A} (m : I.IsMaximal) {ι : A →+* B}
    (i : Function.Injective ι) {ρ : B →+* A ⧸ I} (r : ρ.comp ι = Ideal.Quotient.mk I)
    (reg : ∀ t₀ ∈ T H (⊤ : Subring A), (∀ i, H.wt i ≠ 0 → IsUnit (t₀ i i - 1)) → ∀ g ∈ G H ⊤ (⊤ : Subring A), w476069.w095252 I g t₀ →
      ∃ k ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring A), w476069.w095252 I k 1 ∧ k * g = t * k)
    (a : v298013 H.L g) {d : Fin n → A} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1)) (v' : ∀ i j, H.wt i ≠ H.wt j → IsUnit (d i - d j))
    {k : w427199 n B} (hk : k ∈ G H ⊤ ⊤) (e : (diagonal d).map ι * k = k * g.map ι) :
    diagonal d ∈ T H ⊤ ∧ ∃ ε ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring B), ε.map ι = t * k := by
  obtain ⟨γ, δ⟩ := κ.w858857 A u
  obtain ⟨γ', δ'⟩ := κ.w858857 B (w569781 u ι)
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalRing.eq_maximalIdeal m ▸ inferInstanceAs (IsLocalHom (IsLocalRing.residue A))
  have w075445 := γ'.w667625 hk
  have w273140 := w141970 w075445.1
  have w277076 : diagonal d ∈ T H ⊤ := tor δ ⟨(isUnit_iff_isUnit_det _).2 (by
    have := congrArg det e
    rw [det_mul, det_mul, mul_comm, w273140.mul_right_inj] at this
    exact i ((ι.map_det _).trans (this.trans (ι.map_det _).symm)) ▸ w141970 a.1), w430027 i (by
    rw [← mul_nonsing_inv_cancel_right k (Matrix.map _ _) w273140, e]; exact (w814493 (w814493 w075445 (w468587 a _)) (w472369 w075445)).2)⟩ w826329
  obtain ⟨y, hy, (w : y.map _ = _)⟩ := w127460 _ Ideal.Quotient.mk_surjective γ.two (w147120 ρ γ'.two (fun _ _ => trivial) hk)
  have ay := γ.w667625 hy
  have mm : ∀ z : w427199 n A, (z.map ι).map ρ = z.map (Ideal.Quotient.mk I) := fun z => r ▸ rfl
  have e1 : (y * g * y⁻¹).map (Ideal.Quotient.mk I) = (diagonal d).map (Ideal.Quotient.mk I) := by
    rw [Matrix.map_mul, Matrix.map_mul, w, ← mm g, ← Matrix.map_mul, ← e, Matrix.map_mul, mm, ← w, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ (w141970 ay.1), w823280, mul_one]
  obtain ⟨z, hz, t, ht, w617143, e2⟩ := reg _ w277076 (fun i h => diagonal_apply_eq d i ▸ v i h) _ (by
    letI := Ideal.Quotient.field I
    refine κ.loc A u _ (w814493 (w814493 ay a) (w472369 ay)) _ (Ideal.Quotient.mk I) ?_
    rw [e1]; exact w147120 _ γ.two (fun _ _ => trivial) (w476069.w202949 w277076)) (w545402.2 e1)
  obtain ⟨t, rfl⟩ := w476069.w358790 ht
  have w694113 : (z * y).map ι * k⁻¹ * (diagonal d).map ι = (diagonal t).map ι * ((z * y).map ι * k⁻¹) := by
    rw [← mul_assoc, ← Matrix.map_mul, ← mul_assoc, ← e2, mul_assoc z, nonsing_inv_mul_cancel_right _ _ (w141970 ay.1), ← mul_assoc,
      Matrix.map_mul (M := g), mul_assoc, mul_assoc, ← nonsing_inv_mul_cancel_left k (g.map ι) w273140, ← e, mul_assoc,
      mul_nonsing_inv_cancel_right _ _ w273140]
  have w033666 : ((z * y).map ι * k⁻¹).map ρ = 1 := by
    rw [Matrix.map_mul, mm, Matrix.map_mul, w545402.1 w617143, w823280, one_mul, w, ← Matrix.map_mul, mul_nonsing_inv _ w273140, w823280]
  refine ⟨w277076, _, mul_mem hz hy, _, tor δ' (w814493 (w468587 (γ.w667625 (mul_mem hz hy)) ι) (w472369 w075445)) fun a b h => ?_,
    (nonsing_inv_mul_cancel_right _ _ w273140).symm⟩
  generalize (z * y).map ι * k⁻¹ = M at w694113 w033666 h
  have w574061 : ∀ a b, M a b ≠ 0 → d b = t a := fun a b h => i (mul_left_cancel₀ h (by
    simpa [diagonal_map (map_zero ι), mul_comm] using congrFun₂ w694113 a b))
  by_contra f
  have := v' a b f
  rw [w574061 a b h, w574061 a a fun z => by simpa [z] using congrFun₂ w033666 a a, sub_self] at this
  exact not_isUnit_zero this

section
variable {q : Fin m → Fin n} (i : Function.Injective q) (w : ∀ a, -1 ≤ H.wt a ⬝ᵥ μ) (r : ∀ a, a ∈ Set.range q ↔ H.wt a ⬝ᵥ μ = -1)
include i w r
theorem w489325 (f : w925180 H μ g) (v : w295602 n A) (j) : ∑ a, g (q j) a * v a = ∑ a, g (q j) (q a) * v (q a) :=
  (Fintype.sum_of_injective q i _ _ (fun a h => by
    rw [f _ _ (((r _).1 ⟨j, rfl⟩).trans_lt ((w a).lt_of_ne' (mt (r a).2 h))), zero_mul]) fun _ => rfl).symm
theorem w687994 (f : w925180 H μ g) : (g * g').submatrix q q = g.submatrix q q * g'.submatrix q q :=
  Matrix.ext fun a b => w489325 i w r f (fun c => g' c (q b)) a
theorem w216020 {d : Fin n → A} (f : w925180 H μ k) (f' : w925180 H μ g) (u : IsUnit (k * g)) (v : ∀ a, H.wt a ≠ 0 → IsUnit (d a - 1))
    (e : k * g' = diagonal d * (k * g)) : IsUnit (g'.submatrix q q - g.submatrix q q).det := by
  refine isUnit_of_mul_isUnit_right (x := (k.submatrix q q).det) ?_
  rw [← det_mul, mul_sub, ← w687994 i w r f, ← w687994 i w r f, e, w687994 i w r (w885129 d), ← sub_one_mul, det_mul,
    submatrix_diagonal _ _ i, ← diagonal_one, diagonal_sub, det_diagonal]
  refine (IsUnit.prod_univ_iff.2 fun a => v _ fun z => ?_).mul (isUnit_det_of_right_inverse (B := (k * g)⁻¹.submatrix q q) ?_)
  · simpa [z] using (r _).1 ⟨a, rfl⟩
  · rw [← w687994 i w r (w318516 f f'), mul_nonsing_inv _ (w141970 u), submatrix_one _ i]
end
theorem w076561 (γ : w559729.w161820 H μ A) {a : w151962 n m R} {b : w151962 n m' R'} {d x y} (h : w373940 H a b d x y g) (u : v298013 H.L g) (f : w925180 H μ g) {i}
    (z : H.wt i ⬝ᵥ μ = -1) : (∑ j, d (y (b.t j)) • fun c => y (b.A j c)) i = (g *ᵥ ∑ j, d (x (a.t j)) • fun c => x (a.A j c)) i := by
  rw [w373940, u.2, ← eq_sub_iff_add_eq, ← sub_mul, ← L.w550753] at h
  by_contra e
  have : 0 ≤ H.wt i ⬝ᵥ μ := γ.w743629 (w801746.1 (w304167 f (w141970 u.1).isRegular
    fun a b t => (congrFun₂ h a b).symm.trans ((congrArg d (f a b t)).trans (map_zero d)))) i (sub_ne_zero.2 e)
  omega

end w581521.w556393.w474055
