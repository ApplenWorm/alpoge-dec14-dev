import P.M40531

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.v463352
open Matrix w977758
open L (w954675 w447472 w605519 w101330 w084195 w891079 w307637)
open w209888 (v657442 w525304 w107230 w570455)
open w926680 (w871141)
section
variable {n m : ℕ} {U : w508236 n}
def w827376 (n : ℕ) : w295602 n ℚ →ₗ[ℚ] w295602 n ℂ := (Algebra.linearMap ℚ ℂ).compLeft _
theorem w121806 {P : Submodule ℂ (w295602 n ℂ)} : v015092 U ≤ P ↔ ∀ a ∈ U, w827376 n a ∈ P := Submodule.span_le.trans Set.image_subset_iff
theorem w778369 (A : Matrix (Fin m) (Fin n) ℚ) (a : w295602 n ℚ) : w871141 A *ᵥ w827376 n a = w827376 m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem w231549 {V : w508236 m} {A : Matrix (Fin m) (Fin n) ℚ} (h : ∀ a ∈ U, A *ᵥ a ∈ V) : ∀ a ∈ v015092 U, w871141 A *ᵥ a ∈ v015092 V :=
  (w121806 (P := (v015092 V).comap (w871141 A).mulVecLin)).2 fun a u => show w871141 A *ᵥ w827376 n a ∈ v015092 V by
    rw [w778369]
    exact w121806.1 le_rfl _ (h a u)
theorem w400170 (σ : ℂ ≃+* ℂ) : ∀ x ∈ v015092 U, σ ∘ x ∈ v015092 U := fun _ h =>
  w101330.2 fun φ => w101330.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem w329292 {L : w148367 n} {ε : w427199 n ℂ} (h : ε ∈ w481399 L ℂ) (a : w295602 n ℂ) : ad L ℂ (ε *ᵥ a) = ε * ad L ℂ a := ext_iff_mulVec.2 fun b => by
  rw [w605519, mulVec_mulVec, ← h b, ← mulVec_mulVec, ← mulVec_mulVec, w605519 a, mulVec_neg]
theorem w180654 {L : w148367 n} {ε : w427199 n ℂ} (h : ε ∈ w481399 L ℂ) : εᵀ * w825663 L ℂ = w825663 L ℂ * ε := w307637 fun a b => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a εᵀ, vecMul_transpose, w891079, w891079, w329292 h, w329292 h, ← mul_assoc, h a]
end
section
variable {D : w063846} {U : w508236 D.n} {e : w427199 D.n ℂ}
theorem w364232 {ω : w427199 D.n ℚ} (h : ω ∈ W.w137743 D) : w871141 ω ∈ w481399 D.L ℂ := w629629 fun a => by
  have : (ω * _).map (Rat.castHom ℂ) = (_ * ω).map (Rat.castHom ℂ) := congrArg (·.map (Rat.castHom ℂ)) (h (w011396 ℚ a))
  rwa [Matrix.map_mul, Matrix.map_mul, w379943, w384788] at this
theorem w225901 {P : Submodule ℂ (w295602 D.n ℂ)} : v015092 (v657442 D U) ≤ P ↔ ∀ ω ∈ W.w137743 D, ∀ a ∈ v015092 U, w871141 ω *ᵥ a ∈ P :=
  ⟨fun h ω u a m => h (w231549 (V := v657442 D U) (fun a m => Submodule.subset_span (by exact ⟨ω, u, a, m, rfl⟩)) a m), fun h => w121806.2
    ((Submodule.span_le (p := (P.restrictScalars ℚ).comap (w827376 D.n))).2 fun _ ⟨ω, u, a, m, q⟩ =>
      show w827376 D.n _ ∈ P by
        rw [q, ← w778369]
        exact h ω u _ (w121806.1 le_rfl a m))⟩
theorem w666946 {k : GL (Fin D.n) ℂ} (a : k ∈ G D.L ℂ) (h : ∀ a ∈ v015092 U, k.1 *ᵥ a ∈ v015092 U) : ∀ a ∈ v015092 (v657442 D U), k.1 *ᵥ a ∈ v015092 (v657442 D U) :=
  (w225901 (P := (v015092 (v657442 D U)).comap k.1.mulVecLin)).2 fun ω u x m => show k.1 *ᵥ w871141 ω *ᵥ x ∈ v015092 (v657442 D U) by
    rw [mulVec_mulVec, ← (w306240.1 a).2 _ (w364232 u), ← mulVec_mulVec]
    exact w225901.1 le_rfl ω u _ (h x m)
theorem w788783 (h : w107230 D U e) : w371044 D.L (v015092 (v657442 D U)) e := ⟨h.1, h.2.1, fun x => h.2.2.1.2.1 ⟨x, rfl⟩,
  (w121806 (P := (LinearMap.mulRight ℂ e ∘ₗ LinearMap.mulLeft ℂ e ∘ₗ w447472 D.L ℂ).eqLocus (LinearMap.mulRight ℂ e ∘ₗ w447472 D.L ℂ))).2
    fun a m => show e * ad D.L ℂ (w827376 _ a) * e = ad D.L ℂ (w827376 _ a) * e from ext_iff_mulVec.2 fun x => by
      obtain ⟨y, q⟩ := h.2.2.1.2.2 a m _ ⟨x, rfl⟩
      rw [show ad D.L ℂ (w827376 _ a) = w871141 (ad D.L ℚ a) from w600122 (Rat.castHom ℂ) a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        ← show e *ᵥ y = w871141 (ad D.L ℚ a) *ᵥ e *ᵥ x from q, mulVec_mulVec, h.1]⟩
end
theorem w402042 : w518069 := fun D D' => ⟨0, fun c _ => ⟨(2 * c + 1) ^ D.n * ((Module.finrank ℂ (w427199 D.n ℂ)).factorial *
    (Module.finrank ℂ (w427199 D'.n ℂ)).factorial), fun i q s τ l hl Γ _ ρ ρ' ϱ w670872 h => by
  obtain ⟨-, -, -, w575353, -, -, N, -, w156992⟩ := τ.pl l hl
  intro Γ₁
  have w614498 : ∀ g, (∀ a ∈ v015092 (w525304 D i.U i.t), (w320304 (τ.v l) (ϱ g)).1 *ᵥ a = a) →
      w320304 (τ.v l) (ϱ g) ∈ ⨅ a ∈ v015092 (w525304 D i.U i.t), v817048 a := fun g f =>
    Subgroup.mem_iInf.2 fun a => Subgroup.mem_iInf.2 fun m => w282474.2 (f a m)
  have tor : ∀ (𝔱 : w508236 D.n) (R : w288919 D.L (v015092 𝔱)) w, R.w812906 i.e → w525304 D i.U i.t ≤ 𝔱 → w ∈ v015092 𝔱 → (∀ j,
      w623087 (τ.v l).toVal (τ.r l) (lo D.L w j) (lo D.L τ.h j) ∧ w623087 (τ.v l).toVal (τ.r l) (lo D.L τ.h j) (lo D.L w j)) →
      (∀ g, w570455 𝔱 (ρ g)) → Γ₁.index = 1 := fun 𝔱 R w sl le m N f => Subgroup.index_eq_one.2 (eq_top_iff.2 fun g _ => by
    have a := w595371 h (τ.v l) g
    have t := v062926 h (τ.v l) g (f g)
    refine ⟨⟨⟨a.1, w163699.2 ?_⟩, w614498 g fun a m => t a (w121806.2 (fun a m => w121806.1 le_rfl a (le m)) m)⟩,
      w374330 w575353.le N a (w282474.2 (t w m))⟩
    rintro _ ⟨σ, rfl⟩
    refine v473848 R (fun x u => ?_) (w306240.1 a.1).1 t
    rw [← w487923 σ x, w397021, w096359, w096359, sl.1 _ (w400170 _ _ u)])
  have one : Γ₁.index = 1 → Γ₁.index ≠ 0 ∧ Γ₁.index ≤ (2 * c + 1) ^ D.n * ((Module.finrank ℂ (w427199 D.n ℂ)).factorial *
      (Module.finrank ℂ (w427199 D'.n ℂ)).factorial) := fun e => by
    rw [e]
    exact ⟨one_ne_zero, Nat.succ_le_of_lt (by positivity)⟩
  obtain ⟨w451517, le', w603763, sl, sl', -⟩ := s.w451517
  obtain f | f | ⟨rep, f⟩ := w670872.2
  · exact one (tor _ s.R τ.h sl w451517.mu.2.2.2.2.2 τ.w504903.mem.1 (fun _ => ⟨w305471 w575353.le _, w305471 w575353.le _⟩) f)
  · exact one (tor _ s.R' τ.hw sl' le' τ.w504903.w.1 N f)
  obtain ⟨w457498, h'⟩ := ex l rep
  have w731930 := s.hy.2.2.1
  have d : (w825663 D.L ℂ).det ≠ 0 := w084195 D.mem
  have w032096 := fun g => w133764 h (τ.v l) g (f g).1
  have w265582 := fun g => w265582 h (τ.v l) g h' (f g).2.2
  have ca' : ∀ g, ∀ a ∈ v015092 i.U', (w320304 (τ.v l) (w457498 g)).1 *ᵥ a ∈ v015092 i.U' := fun g =>
    (w121806 (P := (v015092 i.U').comap (w320304 (τ.v l) (w457498 g)).1.mulVecLin)).2 fun a m => by
      obtain ⟨b, u, rfl⟩ := w731930.iso.1.ge m
      have u' := w121806.1 le_rfl b u
      rw [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, ← w778369, w265582 g _ u']
      exact w231549 (fun a m => w731930.iso.1.le ⟨a, m, rfl⟩) _ (w032096 g _ u')
  obtain ⟨A, w160042, A1, A2⟩ := w006465 d ((Units.coeHom _).comp ((w320304 (τ.v l)).comp ϱ)) (fun g => (w306240.1 (w595371 h _ g).1).1)
    fun g => w666946 (w595371 h _ g).1 (w032096 g)
  obtain ⟨B, w858269, w971503, w643057⟩ := w006465 (w084195 D'.mem) ((Units.coeHom _).comp ((w320304 (τ.v l)).comp w457498)) (fun g => (w306240.1 (w595371 h' _ g).1).1)
    fun g => w666946 (w595371 h' _ g).1 (ca' g)
  have w470490 := w702364 w603763.1 (w788783 w731930.fac.1)
  have ce : ∀ g ∈ A, i.e * (w320304 (τ.v l) (ϱ g)).1 = (w320304 (τ.v l) (ϱ g)).1 * i.e := fun g m => A2 g m _ w470490
  have w889717 : ∀ g ∈ B, i.e' * (w320304 (τ.v l) (w457498 g)).1 = (w320304 (τ.v l) (w457498 g)).1 * i.e' := fun g m =>
    w643057 g m _ (w702364 w603763.2.1 (w788783 w731930.fac.2))
  have w221971 : i.ψ * s.ε = i.ψ := by
    rw [← w731930.psi.1, Matrix.mul_assoc, swap d w603763.1.2.1 (w180654 w451517.fa.2.2.1) w451517.fa.2.1]
  have eq : ∀ g ∈ A ⊓ B, ∀ y, i.ψ *ᵥ (w320304 (τ.v l) (ϱ g)).1 *ᵥ y = (w320304 (τ.v l) (w457498 g)).1 *ᵥ i.ψ *ᵥ y := fun g m y => by
    have := (w225901 (P := (i.ψ.mulVecLin ∘ₗ (w320304 (τ.v l) (ϱ g)).1.mulVecLin).eqLocus
      ((w320304 (τ.v l) (w457498 g)).1.mulVecLin ∘ₗ i.ψ.mulVecLin))).2 (fun ω u a v => ?_) (w470490.1.2.2.1 y)
    · replace this : i.ψ *ᵥ (w320304 (τ.v l) (ϱ g)).1 *ᵥ i.e *ᵥ y = (w320304 (τ.v l) (w457498 g)).1 *ᵥ i.ψ *ᵥ i.e *ᵥ y := this
      rwa [mulVec_mulVec y, ← ce g m.1, ← mulVec_mulVec, mulVec_mulVec _ i.ψ i.e, mulVec_mulVec _ i.ψ i.e, w731930.psi.1] at this
    · obtain ⟨z, hz⟩ := w451517.fa.2.2.2 _ (w364232 u)
      have k : ∀ b, i.ψ *ᵥ w871141 ω *ᵥ b = z • i.ψ *ᵥ b := fun b => by
        rw [mulVec_mulVec, ← w221971, Matrix.mul_assoc, hz, Matrix.mul_smul, smul_mulVec]
      show i.ψ *ᵥ (w320304 (τ.v l) (ϱ g)).1 *ᵥ w871141 ω *ᵥ a = (w320304 (τ.v l) (w457498 g)).1 *ᵥ i.ψ *ᵥ w871141 ω *ᵥ a
      rw [mulVec_mulVec a, ← (w306240.1 (w595371 h _ g).1).2 _ (w364232 u), ← mulVec_mulVec, k, k, mulVec_smul, w731930.psi.2 _ (w032096 g a v),
        w731930.psi.2 a v, ← w265582 g a v, mulVec_mulVec _ i.e', w889717 g m.2, ← mulVec_mulVec]
  obtain ⟨w648101, w774279⟩ := w156992 ((A ⊓ B).map ((w320304 (τ.v l)).comp ϱ)) ⟨by
    rintro _ ⟨g, m, rfl⟩
    exact ⟨w595371 h _ g, w163699.2 fun z u => u ▸ ce g m.1⟩, by
    rintro _ ⟨g, m, rfl⟩ y r b j
    have := (int h' (τ.v l) g).v821038 b one_pos.le (((τ.v l).ν.nonneg _).trans (b j)) j
    rwa [one_mul, ← eq g m] at this⟩
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right] at w648101 w774279
  have w269440 := Subgroup.index_dvd_of_le (K := Γ₁) (H := (w646443 D.L (τ.v l).toVal τ.h (τ.r l)).comap ((w320304 (τ.v l)).comp ϱ) ⊓ (A ⊓ B))
    fun g m => ⟨⟨⟨(w595371 h _ g).1, w163699.2 (by
      rintro _ ⟨σ, rfl⟩
      exact A2 g m.2.1 _ (w470490.map σ w400170))⟩, w614498 g (v062926 h _ g (f g).2.1)⟩, m.1⟩
  rw [← Subgroup.relIndex_mul_index inf_le_right] at w269440
  have ne := mul_ne_zero w648101 (Subgroup.index_inf_ne_zero w160042 w858269)
  exact ⟨ne_zero_of_dvd_ne_zero ne w269440, (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) w269440).trans
    (Nat.mul_le_mul w774279 (Subgroup.index_inf_le.trans (Nat.mul_le_mul A1 w971503)))⟩⟩⟩
end w581521.w608183.v463352
