import P.M58395
import P.M99276
import P.M08780

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w358809
open Matrix MvPolynomial w581521.w933418 w581521.w704916 w581521.w704916.P
variable {A A' B Q R R' S S' ι Ω Ω' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing Q] [CommRing R] [CommRing R'] [CommRing S]
  [CommRing S'] {n N : ℕ}

def v811181 (φ : R →+* A) (d : w927134 R) : R →+ A := .mk' (fun a => φ (d a)) fun a b => by rw [map_add, map_add]
theorem w356299 (φ : R →+* A) (d : w927134 R) : w084172 φ (v811181 φ d) := fun a b => by simp [v811181, mul_comm]
def w685942 (φ : R →+* A) (d : w927134 A) : R →+ A := .mk' (fun a => d (φ a)) fun a b => by rw [map_add, map_add]
theorem w630479 (φ : R →+* A) (d : w927134 A) : w084172 φ (w685942 φ d) := fun a b => by simp [w685942, mul_comm]
section
variable (w453864 : w340091)
include w453864
theorem w687099 (ψ : S →+* R) (ψ' : S →+* R') (τ : Ω → R) (τ' : Ω → R') : ∃ (Q : Type) (_ : CommRing Q) (η : R →+* Q) (η' : R' →+* Q),
    η.comp ψ = η'.comp ψ' ∧ (∀ o, η (τ o) = η' (τ' o)) ∧ η.range ⊔ η'.range = ⊤ ∧ (∀ (A : Type) [CommRing A] (ξ : R →+* A) (w005195 : R' →+* A),
      ξ.comp ψ = w005195.comp ψ' → (∀ o, ξ (τ o) = w005195 (τ' o)) → ∃ ζ : Q →+* A, ζ.comp η = ξ ∧ ζ.comp η' = w005195) ∧ ∀ δ δ', w084172 η δ → w084172 η' δ' →
      (∀ a, δ (ψ a) = δ' (ψ' a)) → (∀ o, δ (τ o) = δ' (τ' o)) → ∃ d : w927134 Q, (∀ a, d (η a) = δ a) ∧ ∀ a, d (η' a) = δ' a := by
  obtain ⟨Q, _, η, η', e, g, -, -, u, d⟩ := w453864 _ R R' (eval₂Hom ψ τ) (eval₂Hom ψ' τ')
  have x : ∀ o, η (τ o) = η' (τ' o) := fun o => by simpa using RingHom.congr_fun e (X o)
  refine ⟨Q, _, η, η', RingHom.ext fun a => by simpa using RingHom.congr_fun e (C a), x, g, fun A _ ξ w005195 a b => u A ξ w005195
    (ringHom_ext (fun r => by simpa using RingHom.congr_fun a r) fun o => by simpa using b o), fun δ δ' l l' a b => d δ δ' l l' fun f => ?_⟩
  induction f using MvPolynomial.induction_on with
  | C r => simpa using a r
  | add f g h k => simp only [map_add, h, k]
  | mul_X f o h => rw [map_mul (eval₂Hom ψ τ), map_mul (eval₂Hom ψ' τ'), l, l', h, eval₂Hom_X', eval₂Hom_X', b, x, show η _ = η' _ from RingHom.congr_fun e f]
theorem w432498 (ψ : S →+* R) (μ : S →+* B) (ψ' : S' →+* R') (μ' : S' →+* B) (τ : Ω → R) (σ : Ω → B) (τ' : Ω' → R') (σ' : Ω' → B) :
    ∃ (Q : Type) (_ : CommRing Q) (η : R →+* Q) (β : B →+* Q) (η' : R' →+* Q), η.comp ψ = β.comp μ ∧ η'.comp ψ' = β.comp μ' ∧
      (∀ o, η (τ o) = β (σ o)) ∧ (∀ o, η' (τ' o) = β (σ' o)) ∧ η.range ⊔ β.range ⊔ η'.range = ⊤ ∧
      (∀ (ξ : R →+* ℂ) (z : B →+* ℂ) (w005195 : R' →+* ℂ), ξ.comp ψ = z.comp μ → w005195.comp ψ' = z.comp μ' → (∀ o, ξ (τ o) = z (σ o)) →
        (∀ o, w005195 (τ' o) = z (σ' o)) → ∃ ζ : Q →+* ℂ, ζ.comp η = ξ ∧ ζ.comp β = z ∧ ζ.comp η' = w005195) ∧
      ∀ (d : w927134 R) (D : w927134 B) δ', w084172 η' δ' → (∀ a, δ' (ψ' a) = β (D (μ' a))) →
        (∀ o, d (τ o) = 0 ∧ D (σ o) = 0) → (∀ o, δ' (τ' o) = 0 ∧ D (σ' o) = 0) →
          (∀ a, ∃ b, d (ψ a) = ψ b ∧ D (μ a) = μ b) → ∃ e : w927134 Q, (∀ a, e (η a) = η (d a)) ∧ (∀ a, e (β a) = β (D a)) ∧ ∀ a, e (η' a) = δ' a := by
  obtain ⟨Q₁, _, η, β, a1, a2, a3, w560602, w531508⟩ := w687099 w453864 ψ μ τ σ
  obtain ⟨Q, _, θ, η', w747348, w583709, w462446, w810668, w623347⟩ := w687099 w453864 (β.comp μ') ψ' (β ∘ σ') τ'
  refine ⟨Q, _, θ.comp η, θ.comp β, η', congrArg θ.comp a1, w747348.symm, fun o => congrArg θ (a2 o), fun o => (w583709 o).symm, ?_,
    fun ξ z w005195 c c' t t' => ?_, fun d D δ' l c' t t' c => ?_⟩
  · rw [← RingHom.map_range, ← RingHom.map_range, ← Subring.map_sup, a3, ← RingHom.range_eq_map, w462446]
  · obtain ⟨ζ, rfl, rfl⟩ := w560602 _ ξ z c t
    obtain ⟨ζ, rfl, rfl⟩ := w810668 _ ζ w005195 c'.symm fun o => (t' o).symm
    exact ⟨ζ, rfl, rfl, rfl⟩
  obtain ⟨e, u, v⟩ := w531508 _ _ (w356299 η d) (w356299 β D) (fun a => let ⟨b, x, y⟩ := c a
    (congrArg η x).trans ((RingHom.congr_fun a1 b).trans (congrArg β y).symm)) fun o => by simp [v811181, t o]
  obtain ⟨e', u', v'⟩ := w623347 _ δ' (w356299 θ e) l (fun a => (congrArg θ (v _)).trans (c' a).symm) fun o => by simp [v811181, v, t' o]
  exact ⟨e', fun a => (u' _).trans (congrArg θ (u a)), fun a => (u' _).trans (congrArg θ (v a)), v'⟩
theorem w723427 {F : Type} [Field F] {t : Fin n → R} (h : w957932 t) (w : R →+* F) (k : Subfield F) (m : ∀ i, w (t i) ∈ k) (r : R) :
    IsIntegral k (w r) := by
  obtain ⟨Q, _, η, η', -, -, e, -, u, -⟩ := w453864 _ k R (eval₂Hom (Int.castRingHom k) fun i => ⟨_, m i⟩) (eval₂Hom (Int.castRingHom R) t)
  obtain ⟨ζ, a, rfl⟩ := u F k.subtype w (ringHom_ext' (RingHom.ext_int _ _) fun i => by simp)
  obtain ⟨P, b, c⟩ := w541737 (e h) (η' r)
  exact ⟨P, b, by rw [show algebraMap k F = _ from a.symm, RingHom.comp_apply, ← Polynomial.hom_eval₂, c, map_zero]⟩
end

variable {P : w544874 A N n} {P' : w544874 A' N n} {φ : A →+* B} {φ' : A' →+* B} {D : Fin n → w927134 B} {c : w427199 N B}
theorem w953172 (β : B →+* R) (x : w295602 N B) : (P.ad φ x).map β = P.ad (β.comp φ) (β ∘ x) := w100215 β _ x
theorem w723507 (β : B →+* R) (d : w927134 B) : (P.v748064 φ d).map β = ∑ j, β (d (φ (P.t j))) • (P.Γ j).map (β.comp φ) := by
  ext a b; simp [w544874.v748064, Matrix.sum_apply]
theorem w972672 {pr : ι → B →+* R} (inj : ∀ b, (∀ i, pr i b = 0) → b = 0) {D' : Fin n → w927134 R} (h : ∀ i l b, pr i (D l b) = D' l (pr i b))
    (u : IsUnit c) (m : ∀ i, P.v838904 ((pr i).comp φ) P' ((pr i).comp φ') D' (c.map (pr i))) : P.v838904 φ P' φ' D c := by
  have e : ∀ {a b : B}, (∀ i, pr i a = pr i b) → a = b := fun k => sub_eq_zero.1 (inj _ fun i => by rw [map_sub, k, sub_self])
  have e' : ∀ {κ κ' : Type} {a b : Matrix κ κ' B}, (∀ i, a.map (pr i) = b.map (pr i)) → a = b := fun k =>
    Matrix.ext fun a b => e fun i => congrFun₂ (k i) a b
  refine ⟨fun l => ⟨fun a => e fun i => (h i l _).trans (((m i).ext l).1 a), fun a => e fun i => ?_⟩, ⟨u, fun x => e' fun i => ?_⟩,
    funext fun a => e fun i => congrFun (f := pr i ∘ _) (g := pr i ∘ _) ?_ a, fun l => e' fun i => ?_, e' fun i => ?_⟩
  · simpa only [map_sum, map_mul, h, RingHom.comp_apply] using ((m i).ext l).2 a
  · rw [Matrix.map_mul, Matrix.map_mul, w953172, w953172, w101144]; exact (m i).lie.2 _
  · have : pr i ∘ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = c.map (pr i) *ᵥ ((pr i).comp φ ∘ P.h) - (pr i).comp φ' ∘ P'.h :=
      funext fun a => (map_sub _ _ _).trans (congrArg (· - _) (congrFun (w101144 _ _ _) a))
    rw [w101144, w953172, this]; exact (m i).w392085
  · rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, w723507]
    simp only [h]
    exact (congrArg (· + _) (Matrix.ext fun a b => h i l _)).trans ((m i).flat l)
  · rw [Matrix.map_mul, Matrix.map_mul]
    exact (m i).jac.trans (congrArg (· * _) (Matrix.ext fun a b => (h i b _).symm))
theorem w721434 (ok : P.v364617) (u : IsUnit (2 : A)) (m : P.v838904 φ P' φ' D c) {T : Subring B} (h : ∀ a, φ a ∈ T) (h' : ∀ a, φ' a ∈ T)
    (k : ∀ a b, c a b ∈ T) (l : Fin n) : (∀ b, D l (φ' (P'.t b)) ∈ T) ∧ ∀ a b, D l (c a b) ∈ T := by
  obtain ⟨r, e⟩ := w864864.w569985 ok u
  have j : ∀ b, D l (φ' (P'.t b)) ∈ T := fun b => by
    have := w925655 (w925655 (c := P'.l.map φ') (fun _ _ => h' _) k) (c' := r.map φ) (fun _ _ => h _) b l
    rwa [m.jac, Matrix.mul_assoc, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at this
  refine ⟨j, fun a b => (congrArg (· ∈ T) (congrFun₂ (eq_sub_of_add_eq (m.flat l)) a b)).mpr <| sub_mem (w925655 (fun a b => ?_) k a b)
    (w925655 k (fun _ _ => h _) a b)⟩
  rw [w544874.v748064, Matrix.sum_apply]
  exact sum_mem fun i _ => mul_mem (j i) (h' _)
theorem w793843 {s : v088177} [Fintype ι] {P : w544874 A s.N n} {g : w427199 s.N B} {d : ι → w927134 B} {a : ι → w295602 s.N B} (h : ∀ l, w915899 P φ g (d l) (a l))
    {η : B →+* Q} {δ : w927134 Q} {c : ι → Q} (k : ∀ f, δ (η f) = ∑ l, c l * η (d l f)) :
    w915899 P (η.comp φ) (g.map η) δ (∑ l, c l • fun r => η (a l r)) := by
  refine ⟨fun x => ?_, ?_⟩
  · simp only [RingHom.comp_apply, k, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [(h l).1 x]; simp only [map_sum, map_mul, Finset.mul_sum, mul_assoc]
  have e : P.v748064 (η.comp φ) δ = ∑ l, c l • (P.v748064 φ (d l)).map η := by
    simp only [w723507, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [w544874.v748064, RingHom.comp_apply, k, Finset.sum_smul]
  rw [e, show (g.map η).map δ = ∑ l, c l • (g.map (d l)).map η from Matrix.ext fun i j => by simp [k, Matrix.sum_apply], L.w963047,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [L.w758509, mul_smul_comm, smul_mul_assoc, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add η), (h l).2, Matrix.map_mul, w600122]
  rfl
theorem w805030 {s : v088177} (h : w265173 s A) (φ : A →+* B) : w265173 s B := ⟨map_ofNat φ 2 ▸ h.1.map φ, by
  rw [show w825663 s.L B = φ.mapMatrix (w825663 s.L A) from Matrix.ext fun _ _ => (map_intCast φ _).symm, ← φ.map_det]; exact h.2.map φ⟩
theorem w144338 (u : IsUnit c) (β : B →+* R) : c⁻¹.map β = (c.map β)⁻¹ := (inv_eq_left_inv (by
  rw [← Matrix.map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det c).1 u), Matrix.map_one _ (map_zero β) (map_one β)])).symm
theorem w686974 {m : ℕ} {E : Matrix (Fin N) (Fin m) ℂ} (h : E.rank = N) : ∃ X : Matrix (Fin m) (Fin N) ℂ, E * X = 1 :=
  mulVec_surjective_iff_exists_right_inverse.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (h.trans (Module.finrank_fin_fun ℂ).symm)))
theorem v217777 {s : v088177} {T : Subring Q} {c : w427199 s.N T} {c' : w427199 s.N Q} {q : ℕ} (e : c.map T.subtype = (q : Q) • c') :
    (w925180 c' → w661946 s 1 c' → w925180 c ∧ w661946 s (q : T) c) ∧ ∀ (d : w927134 T) (d' : w927134 Q) a a', (∀ b, (d b).1 = d' b) →
      c'.map d' + c' * ad s.L Q (T.subtype ∘ a) = ad s.L Q (T.subtype ∘ a') * c' → c.map d + c * ad s.L T a = ad s.L T a' * c := by
  refine ⟨fun f l => ⟨fun a b h => Subtype.ext ((congrFun₂ e a b).trans (by rw [Matrix.smul_apply, f a b h, smul_zero]; rfl)),
    fun x => Matrix.map_injective T.subtype_injective ?_⟩, fun d d' a a' h k => Matrix.map_injective T.subtype_injective ?_⟩ <;> beta_reduce
  · rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, Matrix.map_mul, w600122, w600122, w101144, e, map_natCast, smul_mulVec, L.w758509,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← l, one_smul]
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, w600122, w600122, e, smul_mul_assoc, mul_smul_comm, ← k, smul_add]
  exact congrArg (· + _) (Matrix.ext fun i j => (h _).trans ((congrArg d' (congrFun₂ e i j)).trans (by simp)))

end w581521.w167885.w358809
