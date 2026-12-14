import P.M09572

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix Complex w581521.L w581521.LT w581521.w209888 w581521.E w581521.E.w344946 w581521.Top.U Module w581521.w234091 w581521.w209888.R
open w926680 (w871141)
open NormedSpace (exp)
section
variable {n : ℕ} {L : w148367 n} {e A X : w427199 n ℂ} {W C : Submodule ℂ (w295602 n ℂ)}
theorem w784452 (a : ∀ v, A *ᵥ A *ᵥ A *ᵥ v = A *ᵥ v) (c : ∀ v, e *ᵥ A *ᵥ v = A *ᵥ e *ᵥ v) (k : ∀ v ∈ W, A *ᵥ v ∈ W)
    (p : ∀ v ∈ W, v - e *ᵥ v ∈ C) (q : ∀ b, ∃ v ∈ W, e *ᵥ v = e *ᵥ b) (d : finrank ℂ ↥(C ⊓ End.eigenspace A.mulVecLin 1) <
      finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ End.eigenspace A.mulVecLin 1)) : ∃ x ∈ W, e *ᵥ x = x ∧ x ≠ 0 := by
  have w : ∀ v, v ∈ End.eigenspace A.mulVecLin 1 ↔ A *ᵥ v = v := fun v => End.mem_eigenspace_iff.trans (by rw [one_smul, mulVecLin_apply])
  by_contra! z
  refine d.not_ge (((Submodule.finrank_mono (t := (W ⊓ End.eigenspace A.mulVecLin 1).map e.mulVecLin) ?_).trans
    (Submodule.finrank_map_le _ _)).trans (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.id - e.mulVecLin).restrict
      fun v u => ⟨p v u.1, (w _).2 (show A *ᵥ (v - e *ᵥ v) = v - e *ᵥ v by rw [mulVec_sub, ← c, (w v).1 u.2])⟩)
      ((injective_iff_map_eq_zero _).2 fun v u => Subtype.ext (z v.1 v.2.1 (sub_eq_zero.1 (congrArg Subtype.val u)).symm))))
  rintro _ ⟨⟨b, rfl⟩, u⟩
  obtain ⟨v, m, r⟩ := q b
  refine ⟨(2 : ℂ)⁻¹ • (A *ᵥ A *ᵥ v + A *ᵥ v), Submodule.smul_mem _ _ ⟨add_mem (k _ (k v m)) (k v m), (w _).2 (by
    rw [mulVec_add, a, add_comm])⟩, ?_⟩
  have := (w _).1 u
  rw [mulVecLin_apply] at this
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_smul, mulVec_add, c, c, r, this, this, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
theorem w464404 {B : w427199 n ℝ} (h : X * B.map ofReal = B.map ofReal * X) : X * (exp B).map ofReal = (exp B).map ofReal * X := by
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, (X * (exp B).map ofReal).map φ = ((exp B).map ofReal * X).map φ := fun φ =>
    (w565251 φ X _).trans ((w812465 ((w565251 φ X B).symm.trans ((congrArg (·.map φ) h).trans (w222755 φ B X)))).trans (w222755 φ _ X).symm)
  exact Matrix.ext fun i j => Complex.ext (congrFun₂ (q reLm) i j) (congrFun₂ (q imLm) i j)
theorem w918351 {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (a : w295602 n K) (t : w295602 n ℚ) :
    φ ∘ (ad L K (w972854 K t) *ᵥ a) = ad L ℚ t *ᵥ (φ ∘ a) := by
  rw [w824640]
  exact w783970 φ _ a
theorem w035948 {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (f : K →+* K') {U : w508236 n} {a : w295602 n K}
    (h : a ∈ Submodule.span K (w972854 K '' (U : Set _))) : f ∘ a ∈ Submodule.span K' (w972854 K' '' (U : Set _)) :=
  w395428.2 fun ψ => w395428.1 h (ψ ∘ₗ f.toRatAlgHom.toLinearMap)
theorem w366301 {K : Type} [Field K] [CharZero K] {M : w427199 n ℚ} {w : w295602 n K} (h : w246276 K M *ᵥ w = 0) (φ : K →ₗ[ℚ] ℚ) : M *ᵥ (φ ∘ w) = 0 :=
  (w783970 φ M w).symm.trans ((congrArg (φ ∘ ·) h).trans (funext fun _ => φ.map_zero))
theorem w448995 (a : w295602 n ℚ) : w512442 n a = w972854 ℂ a := (w962482 a).trans (funext fun _ => ofReal_ratCast _)
end
variable {l : ℕ} [Fact l.Prime] {S : w911996} {D D₁ : w063846} {k : w870640} {y : w295602 D.n ℝ} {U : w508236 D.n} {g : w427199 D.n ℚ_[l]} {a : w295602 D.n ℚ_[l]}
  {e : w427199 D.n ℂ}
theorem w718810 (w374330 : w306800.w804866 S) (h : y ∈ D.X) (m : g ∈ w611110 l (S.C D) k y) {t} (v : t ∈ D.v804134 y) :
    g *ᵥ w972854 ℚ_[l] t ∈ Submodule.span ℚ_[l] (w972854 ℚ_[l] '' (D.v804134 y : Set _)) := by
  obtain ⟨A, A1, A2⟩ := w370625 (D.v804134 y)
  obtain ⟨d, B, -, d0, q, -⟩ := w106430 (1 - A) (1 - A)
  obtain ⟨u, ⟨σ, -, p⟩, c⟩ := m
  have e0 : ∀ z, w684624 z ∈ D.v804134 y → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ ((B * u (l ^ j)) *ᵥ z - (0 : w427199 D.n ℤ) *ᵥ z) i := fun z w j i => by
    obtain ⟨b, w747348, w583709⟩ := w374330 D σ y u _ p (w958473 h) _ (v023688 (l := l) j) z w
    have r : B *ᵥ b = 0 := w143237 (by rw [w680328, q, smul_mulVec, sub_mulVec, one_mulVec, A2 _ w747348, sub_self, smul_zero, w342578])
    rw [zero_mulVec, ← r, ← mulVec_mulVec, ← mulVec_sub]
    generalize u (l ^ j) *ᵥ z - b = x at w583709
    show _ ∣ ∑ i', B i i' * x i'
    exact Finset.dvd_sum fun i' _ => (w583709 i').mul_left _
  have e1 : (w954871 l B * g) *ᵥ w827376 t = w954871 l (0 : w427199 D.n ℤ) *ᵥ w827376 t :=
    w642718.on ((w642718.const B).mul (show w642718 (fun j => u (l ^ j)) g from c)) (w642718.const (l := l) (0 : w427199 D.n ℤ)) e0 v
  have e2 : w246276 ℚ_[l] ((d : ℚ) • (1 - A)) *ᵥ g *ᵥ w972854 ℚ_[l] t = 0 := by
    rw [show w954871 l (0 : w427199 D.n ℤ) = 0 from Matrix.map_zero _ Int.cast_zero, zero_mulVec, ← mulVec_mulVec] at e1
    rw [← q, w112189]
    exact e1
  generalize g *ᵥ w972854 ℚ_[l] t = w at e2
  refine w395428.2 fun φ => ?_
  have w694113 := w366301 e2 φ
  rw [smul_mulVec, sub_mulVec, one_mulVec] at w694113
  rw [sub_eq_zero.1 ((smul_eq_zero.1 w694113).resolve_left (Nat.cast_ne_zero.2 d0.ne'))]
  exact A1 _
theorem w510523 (t1 : w700457) (w374330 : w306800.w804866 S) (h : y ∈ D.X) (m : g ∈ w611110 l (S.C D) k y) (s : w435135 D.L g a) (κ : ℚ_[l] →+* ℂ) :
    κ ∘ a ∈ v015092 (w568142 D (D.v804134 y) (D.v804134 y) ⊓ D.w481399 (D.w481399 (D.v804134 y))) := by
  have o : a ∈ w831843 D.L (Submodule.span ℚ_[l] (w972854 ℚ_[l] '' (D.v804134 y : Set _))) := w042736 s fun v u => by
    rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ u
    rintro _ ⟨t, v, rfl⟩
    exact w718810 w374330 h m v
  refine w101330.2 (w395428.1 (w035948 κ (w395428.2 fun φ => Submodule.mem_inf.2
    ⟨w215466.2 fun t v => ?_, w860166.2 fun t v => ?_⟩)))
  · rw [w605519, neg_mem_iff, ← w918351, w605519]
    exact w395428.1 (neg_mem (E7.w842896.1 o _ (Submodule.subset_span ⟨t, v, rfl⟩))) φ
  · rw [← w918351, w605519, show ad D.L _ a *ᵥ w972854 _ t = 0 from w276812 s (w903446 t1 m (fun t v =>
      w796401.1 (w663332 v) y (w958473 h).2.2) v), neg_zero]
    exact funext fun _ => φ.map_zero
omit [Fact l.Prime] in
theorem w622517 (h : D.w496948 U y) : ∀ a ∈ w568142 D U U ⊓ D.w481399 (D.w481399 U), ∀ b ∈ w568142 D U U ⊓ D.w481399 (D.w481399 U), ad D.L ℚ a *ᵥ b ∈ v657442 D (D.w107538 U) :=
  fun a u b v => by
    obtain ⟨m, p, c, q, r⟩ := Submodule.mem_sup.1 (w850447 h u.1)
    obtain ⟨m', p', c', q', rfl⟩ := Submodule.mem_sup.1 (w850447 h v.1)
    rw [mulVec_add, w605519 a c', w860166.1 u.2 c' q', neg_zero, add_zero, ← r, w512220, add_mulVec, w605519 c, w860166.1 q m' p', neg_zero,
      add_zero]
    exact w510716 (Submodule.subset_span ⟨m, p, m', p', rfl⟩)
theorem w165886 (w317680 : w001289) {b : w295602 D.n (w564480 l)} (H : ∀ A : w427199 D.n ℚ, (∀ a, A *ᵥ a ∈ U) → ∀ z ≠ 0,
    w065886 {X | ∃ g ∈ w611110 l (S.C D) k y, X = g.map (w075445 l) * w246276 _ A} (v665522 (ad D.L _ b) z * w246276 _ A)) {v} (m : v ∈ w265582 l k y (S.C D))
    (m' : v ∈ Submodule.span (w564480 l) (w972854 _ '' (v657442 D U : Set _))) : ad D.L _ b *ᵥ v ∈ w265582 l k y (S.C D) := by
  obtain ⟨A, A1, A2⟩ := w370625 U
  obtain ⟨f, q⟩ := (Submodule.span_le (p := w293067 D.L (w246276 (w564480 l) A))).2 (Set.image_subset_iff.2 fun t r => w621389 (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← w172034, ← w172034]
    exact w240190 (w413334 (w327887.2 w)) _) t r) m'
  refine w628583 (w034855 _ w344057 w052599) fun j => sub_mem ?_ m
  rw [← q _ fun X c => w681030 (w327887.1 c b).symm, ← Submodule.mem_comap]
  refine (H A A1 _ (w344057 j).2).v957874 ?_
  rintro _ ⟨g, u, rfl⟩
  rw [Submodule.mem_comap, q _ (w160964.1 (w544383 (w075445 l) (w255639.1 (w329786 w317680 u))))]
  exact w837141 (w045378 w317680 u) v m
theorem w069986 (s : w496833 D.L (v015092 (v657442 D U))) (h : w609625 D.L (v015092 (v657442 D U)) e) {φ : w271790 D₁ D} (w168457 : Top.U.w949582 D₁.L D.L φ)
    (w510753 : LinearMap.range φ.mulVecLin = U) (κ : ℚ_[l] →+* ℂ) {P : w295602 D₁.n ℚ_[l] → Prop} {M : Submodule ℂ (w295602 D.n ℂ)}
    (H : ∀ V : w579530 D₁.n ℚ_[l], (∀ ω ∈ v325187 D₁.L ℚ, ∀ a, P a → w246276 _ ω *ᵥ a ∈ V) → ∀ b, b ∈ V)
    (p : ∀ a, P a → e *ᵥ w246276 ℂ φ *ᵥ (κ ∘ a) ∈ M) (b) : e *ᵥ b ∈ M := by
  have f1 : ∀ x, w246276 ℂ φ *ᵥ x ∈ v015092 (v657442 D U) := w887737 (V := (v015092 (v657442 D U)).comap (w246276 ℂ φ).mulVecLin) fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, w172034, ← w448995]; exact R.w451526 (w510716 (w510753.le ⟨v, rfl⟩))
  have f2 : ∀ b, ∃ x, e *ᵥ w246276 ℂ φ *ᵥ x = e *ᵥ b := fun b => by
    obtain ⟨a, u, r⟩ := h.w069986 s b
    obtain ⟨x, rfl⟩ := (w121806 (S := LinearMap.range (w246276 ℂ φ).mulVecLin)).2 (fun a v => (w510753.ge v).elim fun x q =>
      ⟨w972854 ℂ x, (w172034 φ x).trans ((congrArg _ q).trans (w448995 a).symm)⟩) u
    exact ⟨x, r⟩
  have w207706 : ∀ x z, w059037 D.L (e *ᵥ w246276 ℂ φ *ᵥ x) (e *ᵥ w246276 ℂ φ *ᵥ z) = e *ᵥ w246276 ℂ φ *ᵥ ad D₁.L ℂ x *ᵥ z := fun x z => by
    rw [(w168457.v508012 ℂ).w059037, h.hom s (s.sub _ (f1 x))]
  obtain ⟨x, r⟩ := f2 b
  refine r ▸ (w151589 D₁.mem (V := M.comap (e.mulVecLin ∘ₗ (w246276 ℂ φ).mulVecLin)) fun ε c i d x => ?_).ge (Submodule.mem_top (x := x))
  show e *ᵥ w246276 ℂ φ *ᵥ ε *ᵥ x ∈ M
  by_cases z : e *ᵥ w246276 ℂ φ *ᵥ ε *ᵥ x = 0
  · exact z ▸ zero_mem _
  have q : ∀ v, e *ᵥ w246276 ℂ φ *ᵥ ε *ᵥ v = e *ᵥ w246276 ℂ φ *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    refine h.w382957 s (h.w221971 _) fun b u => ?_
    obtain ⟨w, r⟩ := h.min (LinearMap.range (e.mulVecLin ∘ₗ (w246276 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun a u b ⟨w, r⟩ v => by
      obtain ⟨x, q⟩ := f2 a
      rw [h.v089970 s (s.sub a u) v, ← q, ← r]
      exact ⟨_, ((w207706 _ _).trans (congrArg (e *ᵥ w246276 ℂ φ *ᵥ ·) (w845727 c x w).symm)).symm⟩) _ ⟨x, rfl⟩ (h.w221971 _) z b
    rw [← u, ← r]
    refine (w207706 _ _).trans ?_
    rw [mulVecLin_apply, w741582 c, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, mulVec_zero, mulVec_zero]
  letI := κ.toAlgebra
  refine w887737 (V := M.comap (e.mulVecLin ∘ₗ (w246276 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun v => w055028 κ v ▸ H (((M.comap (e.mulVecLin ∘ₗ
    (w246276 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)).restrictScalars ℚ_[l]).comap ((Algebra.linearMap ℚ_[l] ℂ).compLeft _)) (fun ω w a u =>
      show e *ᵥ w246276 ℂ φ *ᵥ ε *ᵥ (κ ∘ (w246276 _ ω *ᵥ a)) ∈ M from ?_) _) x
  obtain ⟨t, r⟩ := w828330 D₁.mem c i d (w413334 w)
  rw [w101144, w263182, mulVec_mulVec _ ε, r, smul_mulVec, mulVec_smul, mulVec_smul, q]
  exact M.smul_mem t (p a u)
end w581521.E7
