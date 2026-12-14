import P.M45324
import P.M48035

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.w771673
open Matrix Set Function w581521.w704916.P w581521.w934757 NumberField TensorProduct
open MvPolynomial (eval₂Hom C)
open w397618 (w340002)
open w933418 (v088177)
variable {k F A B R τ ι : Type} [Field k] [Field F] [CommRing A] [CommRing B] [CommRing R] {N n : ℕ}

def w421579 (w : ι → F) (N : ℕ) : Subring F := .closure (insert (N : F)⁻¹ (range w))
theorem w590529 (w : ι → F) (N : ℕ) (i : ι) : w i ∈ w421579 w N := Subring.subset_closure (.inr ⟨i, rfl⟩)
theorem w988733 (w : ι → F) (N : ℕ) : (N : F)⁻¹ ∈ w421579 w N := Subring.subset_closure (.inl rfl)
theorem w747195 [CharZero F] (w : ι → F) (h : 0 < N) : IsUnit (N : w421579 w N) :=
  .of_mul_eq_one ⟨_, w988733 w N⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 h.ne')))

theorem w796496 [CharZero F] [Algebra k F] [Finite τ] [Finite ι] [DecidableEq τ] (α : B →+* k) (inj : Injective α)
    (den : ∀ a : k, ∃ (d : ℕ) (b : B), d ≠ 0 ∧ d • a = α b) (x : τ → F) (w : ι → F) (D : τ → Derivation ℤ F F) {d₀ : ℕ}
    (hx : ∀ b, x b ∈ w421579 w d₀ ∧ ∀ a ∈ w421579 w d₀, D b a ∈ w421579 w d₀) (h2 : ∀ b c, D b (algebraMap k F c) = 0)
    (h3 : ∀ b c, D b (x c) = if b = c then 1 else 0) (ch : ∀ (d : Derivation ℤ F F) a, (∀ b, d (x b) = 0) → d a = 0) :
    ∃ d, 0 < d ∧ ∀ N, 0 < N → d ∣ N → ∀ (κ : B →+* w421579 w N) (t : τ → w421579 w N), (∀ a, (κ a).1 = algebraMap k F (α a)) →
      (∀ b, (t b).1 = x b) → (eval₂Hom κ t).Etale := by
  have : CharZero k := (algebraMap k F).charZero
  have le : ∀ (O : Subring k) (N : ℕ), (N : k)⁻¹ ∈ O → ∀ a ∈ w421579 w N, a ∈ Algebra.adjoin O (range w) := fun O N h =>
    (Subring.closure_le (t := (Algebra.adjoin O (range w)).toSubring)).2 (insert_subset ((congrArg (· ∈ Algebra.adjoin O (range w))
      ((map_inv₀ (algebraMap k F) _).trans (congrArg _ (map_natCast _ N)))).mp (Subalgebra.algebraMap_mem _ (⟨_, h⟩ : O)))
        Algebra.subset_adjoin)
  obtain ⟨E, hE⟩ := w194048 (w824321 x w (fun b => w750255 (le ⊤ _ trivial _ (hx b).1)) (fun b => D b)
    (fun b => ⟨map_add _, fun a c => by simp [mul_comm]⟩) h2 (fun b c => (h3 b c).trans (if_congr eq_comm rfl rfl))
    (fun b j => w750255 (le ⊤ _ trivial _ ((hx b).2 _ (w590529 w _ j)))) fun δ d z j =>
      ch (.mk' (AddMonoidHom.mk' δ d.1).toIntLinearMap fun a b => (d.2 a b).trans (by simp [mul_comm])) _ z)
  choose d b d0 e using den
  refine ⟨∏ a ∈ E, d a, Finset.prod_pos fun a _ => Nat.pos_of_ne_zero (d0 a), fun N w314287 w269440 κ t hκ ht => ?_⟩
  have n0 : (N : k) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  let O := Localization.Away (N : B)
  obtain ⟨α', a1⟩ : ∃ α' : O →+* k, ∀ a, α' (algebraMap B O a) = α a :=
    ⟨_, IsLocalization.Away.lift_eq (N : B) ((map_natCast α N).symm ▸ n0.isUnit)⟩
  obtain ⟨κ', a2⟩ : ∃ κ' : O →+* w421579 w N, ∀ a, κ' (algebraMap B O a) = κ a :=
    ⟨_, IsLocalization.Away.lift_eq (N : B) ((map_natCast κ N).symm ▸ w747195 w w314287)⟩
  have cp := RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (N : B)) (j := (w421579 w N).subtype.comp κ')
    (k := (algebraMap k F).comp α') (RingHom.ext fun a => by simp [a1, a2, hκ]))
  have w706241 : (N : k)⁻¹ ∈ α'.range := ⟨IsLocalization.Away.invSelf (N : B), eq_inv_of_mul_eq_one_right (by
    rw [← map_natCast α, ← a1, ← map_mul, IsLocalization.Away.mul_invSelf, map_one])⟩
  have f := hE α'.range (fun a m => by
      obtain ⟨c, h⟩ := (Finset.dvd_prod_of_mem d m).trans w269440
      refine (congrArg (· ∈ α'.range) ?_).mp (mul_mem w706241 (mul_mem (natCast_mem _ c) ⟨_, a1 (b a)⟩))
      rw [← e, nsmul_eq_mul, ← mul_assoc (c : k), ← Nat.cast_mul, mul_comm c, ← h, inv_mul_cancel_left₀ n0])
    O _ (eval₂Hom κ' t) α' (w421579 w N).subtype ((IsLocalization.injective_iff_map_algebraMap_eq (.powers (N : B)) α').2 fun x y =>
      ⟨congrArg _, fun h => congrArg _ (inj (by rwa [a1, a1] at h))⟩) Subtype.val_injective (fun _ => Iff.rfl)
    (fun a => ⟨by rintro ⟨a, rfl⟩; exact le _ _ w706241 _ a.2, fun h => Subring.closure_le.2 (by
      rintro _ (⟨⟨_, a, rfl⟩, rfl⟩ | ⟨j, rfl⟩)
      exacts [⟨_, cp a⟩, ⟨⟨_, w590529 w N j⟩, rfl⟩]) (Algebra.mem_adjoin_iff.1 h)⟩)
    (fun a => by rw [MvPolynomial.eval₂Hom_C]; exact cp a) fun b => by rw [MvPolynomial.eval₂Hom_X']; exact ht b
  let := MvPolynomial.algebraMvPolynomial (σ := τ) (R := B) (S := O)
  have := MvPolynomial.isLocalization (σ := τ) (.powers (N : B)) O
  rw [Submonoid.map_powers] at this
  rw [show eval₂Hom κ t = (eval₂Hom κ' t).comp (algebraMap (MvPolynomial τ B) (MvPolynomial τ O)) from
    MvPolynomial.ringHom_ext (fun a => by simp [a2]) fun b => by simp]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (C (N : B)))) f

theorem push (φ : A →+* B) (ι : A →+* R) (e : ι.Etale) (x : B →+* k) (y : R →+* k) (h : y.comp ι = x.comp φ) (σ : k →+* k)
    (hx : ∀ a, σ (x a) = x a) (hy : ∀ a, σ (y a) = y a) : ∃ (R' : Type) (_ : CommRing R') (ι' : B →+* R') (ψ : R →+* R')
      (y' : R' →+* k), ι'.Etale ∧ ψ.comp ι = ι'.comp φ ∧ y'.comp ι' = x ∧ ∀ a, σ (y' a) = y' a := by
  let := φ.toAlgebra
  let := ι.toAlgebra
  let := (x.comp φ).toAlgebra
  have : Algebra.Etale A R := e
  refine ⟨B ⊗[A] R, inferInstance, algebraMap _ _, Algebra.TensorProduct.includeRight.toRingHom, (Algebra.TensorProduct.lift
    (⟨x, fun _ => rfl⟩ : B →ₐ[A] k) (⟨y, RingHom.congr_fun h⟩ : R →ₐ[A] k) fun _ _ => .all _ _).toRingHom,
    RingHom.etale_algebraMap.2 inferInstance, RingHom.ext fun a => Algebra.TensorProduct.includeRight.commutes a,
    RingHom.ext fun a => by simp, fun a => ?_⟩
  induction a with
  | tmul a b => simp [hx, hy]
  | add a b p q => rw [map_add, map_add, p, q]

theorem w980391 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (a : K) :
    ∃ (d : ℕ) (b : 𝓞 K), d ≠ 0 ∧ d • a = algebraMap _ K b :=
  ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic a)).exists_nsmul_eq (𝓞 K)
theorem w086941 (K₁ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₁] {E : Set w340002} (h : E.Finite) : ∃ K, K₁ ≤ K ∧ FiniteDimensional ℚ K ∧
    ∃ (j : K →+* w340002) (d : ℕ), 0 < d ∧ (∀ a, (j a).1 = a) ∧ ∀ q ∈ E, q.1 ∈ K ∧ ∀ N, d ∣ N → ∃ b : 𝓞 K, j b = N * q := by
  have := (h.image Subtype.val).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Subtype.val '' E) (by
    rintro _ ⟨q, -, rfl⟩; exact (mem_algebraicClosure_iff.1 q.2).isIntegral)
  have fd := IntermediateField.finiteDimensional_sup K₁ (IntermediateField.adjoin ℚ (Subtype.val '' E))
  have m : ∀ q ∈ E, q.1 ∈ K₁ ⊔ IntermediateField.adjoin ℚ (Subtype.val '' E) := fun q p =>
    le_sup_right (a := K₁) (IntermediateField.subset_adjoin _ _ ⟨q, p, rfl⟩)
  refine ⟨_, le_sup_left, fd, ?_⟩
  generalize K₁ ⊔ IntermediateField.adjoin ℚ (Subtype.val '' E) = K at fd m
  have := h.fintype
  choose d b d0 e using fun q : E => w980391 K ⟨_, m q q.2⟩
  refine ⟨(IntermediateField.inclusion (le_algebraicClosure ℚ ℂ K)).toRingHom, ∏ q, d q,
    Finset.prod_pos fun q _ => Nat.pos_of_ne_zero (d0 q), fun _ => rfl, fun q p => ⟨m q p, fun N v => ?_⟩⟩
  obtain ⟨c, rfl⟩ := (Finset.dvd_prod_of_mem d (Finset.mem_univ ⟨q, p⟩)).trans v
  refine ⟨c * b ⟨q, p⟩, ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast, ← e, nsmul_eq_mul, map_mul, map_mul, map_natCast, map_natCast,
    Nat.cast_mul, ← mul_assoc, mul_comm (c : w340002)]
  rfl

variable (P : w544874 A N n) (φ : A →+* B) (d : Fin n → Derivation ℤ B B)
def up : w544874 B N n :=
  ⟨φ ∘ P.t, d, fun i => (P.c i).map φ, φ ∘ P.h, fun i => (P.Γ i).map φ, P.l.map φ, fun Q => (P.τ Q).map φ⟩
variable {P φ d}
theorem w140301 (ok : P.v364617) (h : ∀ i a, d i (φ a) = φ (P.d i a)) (cm : ∀ i j a, d i (d j a) = d j (d i a)) : (up P φ d).v364617 := by
  have w636601 := w028621 (show P.w938593 φ ∅ (up P φ d) from ⟨rfl, rfl, fun _ => rfl, by simp, fun i => ⟨rfl, rfl, h i⟩⟩)
  have w457948 : ∀ i (M : w427199 N A), (M.map (P.d i)).map φ = (M.map φ).map (d i) := fun i M => Matrix.ext fun _ _ => (h i _).symm
  refine ⟨fun i j => ⟨(h i _).trans (by rw [(ok.dt i j).1]; split_ifs <;> simp), cm i j⟩, Lie.map ok.lie φ, ⟨?_, ?_⟩, fun i j => ?_,
    fun i j => ?_, fun i b => ?_, eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ => Submodule.smul_mem _ _ ?_⟩
  · have := congrArg φ.mapMatrix ok.w779923.1
    simp only [map_pow, RingHom.mapMatrix_apply, w100215] at this
    exact this
  · have := congrArg (·.map φ) ok.w779923.2
    simp only [Matrix.map_mul, Matrix.map_neg _ (map_neg φ), w100215] at this
    exact this
  · have := congrArg φ.mapMatrix (ok.w107538 i j)
    simp only [map_sub, map_mul, map_add, RingHom.mapMatrix_apply, w100215, w457948] at this
    exact this
  · have := congrArg φ.mapMatrix (ok.w642268 i j)
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, w457948] at this
    exact this
  · rw [← w636601]
    exact (φ.map_dotProduct _ _).symm.trans (by rw [ok.w076561]; split_ifs <;> simp)
  · obtain ⟨l, z, r, e⟩ := Submodule.mem_span_set'.1 (ok.gen.ge trivial : Pi.single i 1 ∈ _)
    choose w b p using fun j => (r j).2
    refine (congrArg (· ∈ _) (funext fun l => ?_ : ∑ j, φ (z j) • (up P φ d).w324956 (w j) (b j) = Pi.single i 1)).mp
      (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩))
    simpa [← w636601, p, Pi.single_apply, apply_ite φ] using congrArg φ (congrFun e l)
theorem w507156 {s : v088177} {P : w544874 A s.N n} {𝒬} {ψ : B →+* R} {g} : v463352 (up P φ d) 𝒬 ψ g ↔ v463352 P 𝒬 (ψ.comp φ) g :=
  and_congr Iff.rfl (forall₂_congr fun _ _ => Eq.congr_right (MvPolynomial.map_map _ _ _))
theorem v187437 {s : v088177} {P : w544874 A s.N n} {𝒬 g} (h : v463352 P 𝒬 φ g) (σ : B →+* R) : v463352 P 𝒬 (σ.comp φ) (g.map σ) :=
  ⟨w884072 h.1 σ, fun Q q => by
    rw [RingHom.ext_int (Int.castRingHom R) (σ.comp (Int.castRingHom B)), ← w388901, h.2 Q q, MvPolynomial.map_map]⟩
def v163401 (S : Subring B) (d : Derivation ℤ B B) (h : ∀ a ∈ S, d a ∈ S) : Derivation ℤ S S :=
  .mk' (AddMonoidHom.mk' (fun f : S => (⟨_, h f f.2⟩ : S)) fun f g => Subtype.ext (map_add d f.1 g.1)).toIntLinearMap
    fun f g => by ext; exact d.leibniz f.1 g.1

end w581521.w704916.w771673
