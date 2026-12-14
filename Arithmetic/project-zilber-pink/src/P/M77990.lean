import P.M31180

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w761373
open Matrix Finset w581521.w851932 w581521.L w581521.w260135.A Polynomial
open w380013 (w871026)
open w380013.H (w025910 w770129 v780494)
open E (w870640)
section
variable {n m : ℕ} {R : Type} [Field R] [CharZero R] {L : w148367 n} {L' : w148367 m} {v : w295602 n R}
abbrev w693447 (R : Type) [Field R] [CharZero R] (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) R := A.map (Rat.castHom R)
theorem w585816 (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ v = 0) : v = 0 :=
  _root_.funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
theorem w783970 (φ : R →ₗ[ℚ] ℚ) (A : Matrix (Fin m) (Fin n) ℚ) (v : w295602 n R) : φ ∘ (w693447 R A *ᵥ v) = A *ᵥ (φ ∘ v) := _root_.funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem w849442 (φ : R →ₗ[ℚ] ℚ) (v : w295602 n R) (a : w295602 n ℚ) : φ ∘ (ad L R v *ᵥ w161593 R a) = ad L ℚ (φ ∘ v) *ᵥ a := by
  rw [w605519, w605519 _ a, ← w783970, w693447, v620471]
  exact _root_.funext fun _ => map_neg φ _
theorem w016347 (A : Matrix (Fin m) (Fin n) ℚ) (a : w295602 n ℚ) : w693447 R A *ᵥ w161593 R a = w161593 R (A *ᵥ a) := (w026722 (Rat.castHom R) A a).symm
theorem w075074 {A B : Matrix (Fin m) (Fin n) R} (h : ∀ a, A *ᵥ w161593 R a = B *ᵥ w161593 R a) : A = B := Matrix.ext fun i j => by
  simpa [mulVec, dotProduct, w161593, Pi.single_apply, apply_ite] using congrFun (h (Pi.single j 1)) i
theorem w696430 (a b : w295602 n ℚ) : w161593 R (a + b) = w161593 R a + w161593 R b := _root_.funext fun _ => Rat.cast_add _ _
theorem w502135 {α : Matrix (Fin m) (Fin n) ℚ} (h : ∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) (v : w295602 n R) :
    w693447 R α * ad L R v = ad L' R (w693447 R α *ᵥ v) * w693447 R α := w075074 fun a => sub_eq_zero.1 (w585816 fun φ => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, w016347, show ∀ a b : w295602 m R, φ ∘ (a - b) = φ ∘ a - φ ∘ b from fun _ _ =>
    _root_.funext fun _ => map_sub φ _ _, w783970, w849442, w849442, w783970, mulVec_mulVec, h, mulVec_mulVec, sub_self])
theorem w382719 (v : w295602 n R) : ∃ ω : w295602 n R →ₗ[R] R, v ≠ 0 → ∀ t s, ad L R t *ᵥ v = s • v → ω t = s := by
  by_cases h : v = 0
  · exact ⟨0, fun k => (k h).elim⟩
  obtain ⟨j, k⟩ := Function.ne_iff.1 h
  exact ⟨(v j)⁻¹ • LinearMap.proj j ∘ₗ (-(ad L R v).mulVecLin), fun _ t s e => by
    show (v j)⁻¹ * (-(ad L R v *ᵥ t)) j = s
    rw [← w605519, e, Pi.smul_apply, smul_eq_mul, mul_comm, mul_inv_cancel_right₀ k]⟩
end
variable {D D' : w063846} {U V 𝔱 : w508236 D.n} {x y : w295602 D.n ℝ} {δ : w427199 D.n ℚ} {v w : w295602 D.n ℂ}
theorem w848276 (h : U ≤ D.w481399 V) : V ≤ D.w481399 U := fun a p => w860166.2 fun b q => by rw [w605519, w860166.1 (h q) a p, neg_zero]
theorem w699883 (a : U ≤ D.w481399 U) (b : V ≤ D.w481399 V) (c : U ≤ D.w481399 V) : U ⊔ V ≤ D.w481399 (U ⊔ V) :=
  sup_le (w848276 (sup_le a (w848276 c))) (w848276 (sup_le c b))
theorem w727087 : D.Sub (D.w481399 U) := fun a p b q => w860166.2 fun c r => by
  rw [v511422, w860166.1 p c r, w860166.1 q c r, w611040, zero_mulVec, mulVec_zero, add_zero]
theorem w819045 (h : U ≤ V) : v015092 U ≤ v015092 V := fun _ p => w101330.2 fun φ => h (w101330.1 p φ)
theorem w627977 {a} (h : a ∈ U) : w161593 ℂ a ∈ v015092 U := Submodule.subset_span ⟨a, h, rfl⟩
theorem w908449 : v015092 (U ⊔ V) ≤ v015092 U ⊔ v015092 V := w121806 fun _ h => by
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 h
  exact w696430 (R := ℂ) a b ▸ Submodule.add_mem_sup (w627977 p) (w627977 q)
theorem w384097 (h : U ≤ D.w481399 V) (a : v ∈ v015092 V) (b : w ∈ v015092 U) : ad D.L ℂ v *ᵥ w = 0 :=
  w121806 (W := LinearMap.ker (ad D.L ℂ v).mulVecLin) (fun c p => w585816 fun φ => (w849442 φ v c).trans (w860166.1 (h p) _ (w101330.1 a φ))) b
theorem w028733 (h : ad D.L ℂ v *ᵥ w = 0) : Commute (ad D.L ℂ v) (ad D.L ℂ w) := sub_eq_zero.1 (by rw [← w343292, h, w611040])
theorem w864067 (h : D.w107538 U = ⊥) : U ≤ D.w481399 U := fun a p => w860166.2 fun b q => h.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
theorem w337623 (mt : w871026 D 𝔱 x) : D.w296332 x :=
  have l : D.v804134 x ≤ 𝔱 := sInf_le mt.1.2
  ⟨mt.1.1, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact (mt.2 b).1 (l q) a (l p))⟩
def v017302 (x : w295602 D.n ℝ) (W : w943200 D.n ℂ) : Prop := W ≤ v015092 (D.v804134 x) ∧ ∀ (ι : Type) [Fintype ι] (m : ι → ℚ) (w : ι → w295602 D.n ℂ)
  (ω : ι → w295602 D.n ℂ →ₗ[ℂ] ℂ), (∀ i, m i ≠ 0 → w i ≠ 0 ∧ ∀ z ∈ v015092 (D.v804134 x), ad D.L ℂ z *ᵥ w i = ω i z • w i) →
    W ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i) → v015092 (D.v804134 x) ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i)
theorem w357615 {W} (c : D.w296332 x) (h : w840135 x W) : v017302 x W := ⟨h.1, fun ι _ m w ω a b z p => by
  let e := (Fintype.equivFin {i // m i ≠ 0}).symm
  obtain ⟨d, A, -, d0, q, -⟩ := w234091.w404253 (fun j => m (e j)) (fun j => m (e j))
  have k : ∀ z, ∑ j, A j * ω (e j) z = d * (∑ i, (m i : ℂ) • ω i) z := fun z => by
    rw [LinearMap.sum_apply, mul_sum]
    refine Fintype.sum_of_injective (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun i r => ?_) fun j => ?_
    · simp [show m i = 0 from by_contra fun s => r ⟨e.symm ⟨i, s⟩, by simp⟩]
    · have : (A j : ℂ) = d * m (e j) := by exact_mod_cast (congrFun q j : (A j : ℚ) = d * m (e j))
      rw [this, mul_assoc]; rfl
  have w622489 : w476996 x = D.v804134 x := inf_eq_left.2 (w864067 c.2)
  have := h.2 _ A _ _ (fun j => w622489 ▸ a _ (e j).2) (fun z p => by
    rw [k, sup_le b (w121806 fun a r => by rw [c.2.le r]; exact (_root_.funext fun _ => Rat.cast_zero : w161593 ℂ 0 = 0) ▸ zero_mem _) p.2, mul_zero]) z (w622489 ▸ p)
  exact (mul_eq_zero.1 ((k z).symm.trans this)).resolve_left (Nat.cast_ne_zero.2 d0.ne')⟩
theorem both {l : ℕ} [Fact l.Prime] (w553964 : w938007) (P : v921748 l) (w748634 : w234091.w276988) (fin : w383877) {C : D.v410370} {C' : D'.v410370} {k k' : w870640} {y'}
    (h : C.w231743 k y) (h' : C'.w231743 k' y') {W} (H : ∀ σ g X g' X', w892023 C y σ g X → w892023 C' y' σ g' X' → P.j ∘ X' ∈ v750528 C' k' y' P → P.j ∘ X ∈ W) :
    v750528 C k y P ≤ W := by
  obtain ⟨E, f, a, b⟩ := deep w553964 P w748634 fin h'
  have := h.2.1
  rw [← w814196 w553964 P (le_sup_left : k ≤ k ⊔ E)]
  refine w087556.2 fun σ g X s r => ?_
  obtain ⟨g', X', r'⟩ := b σ fun c p => s c ((le_sup_right : E ≤ k ⊔ E) p)
  exact H σ g X g' X' r r' (w087556.1 le_rfl σ g' X' (fun c p => s c ((le_sup_right : E ≤ k ⊔ E) (a p))) r')
def w071842 (π : w427199 D.n ℂ) : Prop := π * π = π ∧ ∀ σ : w509195, (π.map σ)ᵀ * w825663 D.L ℂ = w825663 D.L ℂ * (π.map σ).map (starRingEnd ℂ)
theorem v761929 (sep : w973852) (w109143 : w851079) (mt : w871026 D 𝔱 x) : ∃ (S : Finset ℂ) (f : ℂ → w427199 D.n ℂ) (ω : ℂ → w295602 D.n ℂ →ₗ[ℂ] ℂ) (r : ℂ → ℕ),
    ∑ b ∈ S, f b = 1 ∧ (∀ b ∈ S, f b ≠ 0 ∧ 0 < r b ∧ (f b).trace = r b ∧ ∀ t ∈ v015092 𝔱, ad D.L ℂ t * f b = ω b t • f b ∧
      f b * ad D.L ℂ t = ω b t • f b) ∧ ∀ T ⊆ S, w071842 (∑ b ∈ T, f b) ∧ ∀ Z, (∀ b ∈ T, ∀ c ∈ S, c ∉ T → ∃ t ∈ v015092 𝔱, ω b t ≠ ω c t ∧
        Commute Z (ad D.L ℂ t)) → Commute (∑ b ∈ T, f b) Z := by
  obtain ⟨δ, sp, -⟩ := sep D 𝔱 x mt
  obtain ⟨ω, _, hω⟩ := tor mt sp
  have K := w380013.H.w084669 sp.2.2.1
  have fx : ∀ (R : Type) [Field R] [CharZero R] (t : w295602 D.n R), (∀ φ : R →ₗ[ℚ] ℚ, φ ∘ t ∈ 𝔱) → w693447 R δ *ᵥ t = t := fun R _ _ t p =>
    sub_eq_zero.1 (w585816 fun φ => (_root_.funext fun _ => map_sub φ _ _ : _ = φ ∘ _ - φ ∘ t).trans (by
      rw [w783970, sp.1.2.2 _ (p φ), sub_self]))
  have nm := (w109143 D x mt.1.1 δ sp.1.1.1 sp.1.2.1 (fx ℝ x (w990276.1 mt.1.2.2))).2.2.1
  have hm : w954675 D.L (w770129 ℂ δ) := w502135 sp.1.1.1
  have e1 : ∀ b, w770129 ℂ δ * v780494 (w025910 δ) δ b = b • v780494 (w025910 δ) δ b := fun b => Matrix.ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, K.w648953, smul_mulVec]
  have e2 : ∀ b ∈ w025910 δ, ∀ c ∈ w025910 δ, v780494 (w025910 δ) δ b * v780494 (w025910 δ) δ c = if b = c then v780494 (w025910 δ) δ c else 0 := fun b p c q =>
    Matrix.ext_iff_mulVec.2 fun v => by
      rw [← mulVec_mulVec]
      split_ifs with s
      · exact w380013.H.w229541 p (s ▸ K.w648953 _ v)
      · exact (w380013.H.w047870 (K.w648953 c v) _).trans (by
          rw [coe_aeval_eq_eval, show eval c _ = 0 from Lagrange.eval_basis_of_ne (v := id) s q, zero_smul, zero_mulVec])
  have w694113 : ∀ b ∈ w025910 δ, ∀ t ∈ v015092 𝔱, ad D.L ℂ t * v780494 (w025910 δ) δ b = ω b t • v780494 (w025910 δ) δ b ∧
      v780494 (w025910 δ) δ b * ad D.L ℂ t = ω b t • v780494 (w025910 δ) δ b := fun b p t q => by
    have c : Commute (ad D.L ℂ t) (v780494 (w025910 δ) δ b) := Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℂ _)
      ((hm t).trans (by rw [show w770129 ℂ δ *ᵥ t = t from fx ℂ t (w101330.1 q)])).symm
    rw [← c.eq, and_self]
    exact Matrix.ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, (hω b p).1 t q _ (K.w648953 b v), smul_mulVec]
  have cut : ∀ {p q : ℂ → w427199 D.n ℂ} {Z : w427199 D.n ℂ}, ∑ b ∈ w025910 δ, p b = 1 → ∑ b ∈ w025910 δ, q b = 1 → ∀ T ⊆ w025910 δ,
      (∀ b ∈ T, ∀ c ∈ w025910 δ, c ∉ T → p b * Z * q c = 0 ∧ p c * Z * q b = 0) → (∑ b ∈ T, p b) * Z = Z * ∑ b ∈ T, q b :=
    fun {p q Z} a a' T s h => by
      rw [← mul_one (_ * Z), ← a', ← sum_sdiff s, mul_add, ← one_mul (Z * _), ← a, ← sum_sdiff s, add_mul, ← mul_assoc, ← mul_assoc,
        add_left_inj, sum_mul _ _ Z, sum_mul _ _ Z, sum_mul_sum, sum_mul_sum, sum_eq_zero fun b u => sum_eq_zero fun c w =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).1, sum_eq_zero fun c w => sum_eq_zero fun b u =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).2]
  have z0 : ∀ {a b : ℂ} {Y : w427199 D.n ℂ}, a ≠ b → a • Y = b • Y → Y = 0 := fun n e => by_contra fun h => n (smul_left_injective ℂ h e)
  refine ⟨w025910 δ, _, ω, fun b => Module.finrank ℂ (LinearMap.range (toLin' (v780494 (w025910 δ) δ b))), K.v122109, fun b p => ?_, fun T s =>
    ⟨⟨?_, fun σ => ?_⟩, fun Z h => cut K.v122109 K.v122109 T s fun b p c q n => ?_⟩⟩
  · obtain ⟨v, v0, e⟩ := w380013.H.w583687 p
    have i := w380013.H.w229541 p e
    refine ⟨fun z => v0 (by rw [← i, z, zero_mulVec]), Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, v, i⟩, fun z =>
      v0 (congrArg Subtype.val z)⟩, ?_, w694113 b p⟩
    rw [← trace_toLin'_eq]
    exact (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [e2 b p b p, if_pos rfl]))).trace
  · rw [sum_mul_sum]
    exact sum_congr rfl fun b p => (sum_congr rfl fun c q => e2 b (s p) c (s q)).trans (by rw [sum_ite_eq, if_pos p])
  · have mp : ∀ τ : ℂ →+* ℂ, ∑ b ∈ w025910 δ, τ.mapMatrix (v780494 (w025910 δ) δ b) = 1 ∧ ∀ b, w770129 ℂ δ * τ.mapMatrix (v780494 (w025910 δ) δ b) =
        τ b • τ.mapMatrix (v780494 (w025910 δ) δ b) := fun τ => ⟨by rw [← map_sum, K.v122109, map_one], fun b => by
      rw [← show τ.mapMatrix (w770129 ℂ δ) = w770129 ℂ δ from Matrix.ext fun _ _ => map_ratCast τ _, ← map_mul, e1]
      exact Matrix.ext fun _ _ => map_mul τ _ _⟩
    obtain ⟨a1, a2⟩ := mp σ
    obtain ⟨w747348, w583709⟩ := mp ((starRingEnd ℂ).comp σ)
    have o := hm.w825663 (g' := w770129 ℂ δ⁻¹) (by rw [← map_mul, mul_nonsing_inv _ sp.1.2.1.isUnit, map_one])
    have k : ∀ b, ∀ c ∈ w025910 δ, b ≠ c → ((σ : ℂ →+* ℂ).mapMatrix (v780494 (w025910 δ) δ b))ᵀ * w825663 D.L ℂ *
        ((starRingEnd ℂ).comp σ).mapMatrix (v780494 (w025910 δ) δ c) = 0 := fun b c q n => z0 (σ.injective.ne n) (by
      have u : σ c * starRingEnd ℂ (σ c) = 1 := by rw [Complex.mul_conj', nm _ (v482624 σ (w041353.1 q))]; simp
      conv_rhs => rw [← o, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, a2, w583709, transpose_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [show σ c * ((starRingEnd ℂ).comp σ) c = 1 from u, one_smul, smul_mul_assoc]; rfl)
    have := cut (p := fun b => ((σ : ℂ →+* ℂ).mapMatrix (v780494 (w025910 δ) δ b))ᵀ) (by rw [← transpose_sum, a1, transpose_one]) w747348 T s
      fun b p c q n => ⟨k b c q fun e => n (e ▸ p), k c b (s p) fun e => n (e ▸ p)⟩
    rwa [← transpose_sum, ← map_sum, ← map_sum] at this
  · obtain ⟨t, m, d, z⟩ := h b p c q n
    have k : ∀ b ∈ w025910 δ, ∀ c ∈ w025910 δ, ω b t ≠ ω c t → v780494 (w025910 δ) δ b * Z * v780494 (w025910 δ) δ c = 0 := fun b p c q d => z0 d (by
      rw [← mul_smul_comm (ω c t), ← (w694113 c q t m).1, ← mul_assoc, mul_assoc _ Z (ad D.L ℂ t), z.eq, ← mul_assoc, (w694113 b p t m).2,
        smul_mul_assoc, smul_mul_assoc])
    exact ⟨k b (s p) c q d, k c q b (s p) d.symm⟩

end w581521.w260135.w761373
