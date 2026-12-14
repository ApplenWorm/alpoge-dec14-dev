module
public import P.M28183

@[expose] public section

noncomputable section

namespace w439130.w250134

open IntermediateField Module w563048.V w655421

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsAlgClosed k] [w523590 k L] [IsGalois F k] [CharZero F]

private def w767051 (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : v921748 k L) : v921748 k L :=
  ⟨P.1.comap (φ : L →+* L), fun g => by
      obtain ⟨f, hf⟩ := P.2.1 g
      exact ⟨φ.symm f, by simp [hf]⟩,
    fun a ha => by simpa [hφ] using P.2.2 (s a) ((map_ne_zero s).2 ha)⟩

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [w523590 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem w925135 (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : v921748 k L) (f : L) :
    (w767051 φ s hφ P).v121985 f = P.v121985 (φ f) := rfl

omit [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem w704422 {x : L} (hx : w903725 k x) (P : v921748 k L) :
    w084503 k x P = -P.v121985 (w093574 k x P.u) := by
  have h := w534764 hx (w847504 P) x
  rw [w853243 hx] at h
  have ha : w093574 k x P.u ≠ 0 := left_ne_zero_of_mul_eq_one h.symm
  have hb : w093574 k P.u x ≠ 0 := right_ne_zero_of_mul_eq_one h.symm
  have e := congrArg P.v121985 h
  rw [P.v232594 ha hb, ← map_one (algebraMap k L), P.w621130] at e
  rw [w084503]
  linarith

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem w730272 {x : K} (hsep : w903725 k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (f : L) :
    w093574 k (algebraMap K L x) (φ f) = φ (w093574 k (algebraMap K L x) f) := by
  set d := w093574 k (algebraMap K L x)
  have hs : ∀ c, φ.symm (algebraMap k L (s c)) = algebraMap k L c := fun c => by
    rw [AlgEquiv.symm_apply_eq, hφ]
  let D : L →ₗ[k] L :=
    { toFun := fun f => φ.symm (d (φ f))
      map_add' := fun a b => by simp
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, hφ, ← Algebra.smul_def, Derivation.map_smul,
          Algebra.smul_def, map_mul, hs, ← Algebra.smul_def] }
  let D' : Derivation k L L := Derivation.mk' D fun a b => by
    simp [D, Derivation.leibniz, smul_eq_mul]
  have h1 : D' (algebraMap K L x) = 1 := by
    simp [D', D, d, AlgEquiv.commutes, w853243 hsep]
  have e := congrArg (fun δ : Derivation k L L => δ f) (w980338 hsep D')
  simp only [h1, one_smul] at e
  exact (AlgEquiv.symm_apply_eq φ).mp e

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem w268820 {x : K} (hsep : w903725 k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : v921748 k L) :
    w084503 k (algebraMap K L x) (w767051 φ s hφ P) = w084503 k (algebraMap K L x) P := by
  set P' := w767051 φ s hφ P
  have hd : w093574 k (algebraMap K L x) ≠ 0 := fun e => by
    simpa [e] using w853243 hsep
  have hu : P.v121985 (φ P'.u) = 1 := P'.w622521.2.1
  rw [w704422 hsep, w704422 hsep, w925135, ← w730272 hsep φ s hφ, v921748.v121985, v921748.v121985,
    (w985506 hd P hu).2]

theorem w544120 {x : K} (hx : Transcendental F x) (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) {n : ℕ} {u : L}
    (hu : u ∈ w943667 k (algebraMap K L x) n) : φ u ∈ w943667 k (algebraMap K L x) n := by
  have hsep := w798476 k L hx
  rw [w943667, w459524] at hu ⊢
  intro P
  have h := hu (w767051 φ s hφ P)
  rwa [Finsupp.smul_apply, w038727 hsep, w268820 hsep, ← w038727 hsep,
    ← Finsupp.smul_apply] at h

variable (k L)

theorem w420521 {x : K} (hx : Transcendental F x) (n : ℕ) :
    Submodule.span k (algebraMap K L '' (v124024 F k L x n : Set K)) = w943667 k (algebraMap K L x) n := by
  obtain ⟨act, hact⟩ := w892681 F K k L
  exact w800770 hact _ fun s _ hu => w544120 hx (act s) s (hact s) hu

omit [IsGalois F k] [CharZero F] in
theorem w116475 {x : K} (hx : Transcendental F x) (n : ℕ) :
    FiniteDimensional F (v124024 F k L x n) := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis F (v124024 F k L x n)
  have hli : LinearIndependent F ((v124024 F k L x n).subtype ∘ b) :=
    b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hk := w807277 k L hli
  have : FiniteDimensional k (w943667 k (algebraMap K L x) n) := w672932 _
  let v : _ → w943667 k (algebraMap K L x) n := fun i => ⟨algebraMap K L (b i), (b i).2⟩
  have w573381 : LinearIndependent k v := LinearIndependent.of_comp (Submodule.subtype _) hk
  have := w573381.finite_of_isNoetherian
  exact Module.Finite.of_basis b

theorem w882353 {x : K} (hx : Transcendental F x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ w236986 k L) :
    finrank F (v124024 F k L x n) = (2 * n - 1) * (w236986 k L - 1) := by
  have h := w931112 (w798476 k L hx) hn hg
  rw [← w420521 k L hx n, w118304 k L] at h
  have h2 : 1 ≤ 2 * n := by omega
  have h3 : 1 ≤ w236986 k L := by omega
  zify [h2, h3]
  exact h

variable {k L} in
theorem w091057 {x : K} (hx : Transcendental F x) {n : ℕ} {ι : Type} {e : ι → K}
    (he : Submodule.span F (Set.range e) = v124024 F k L x n) :
    Submodule.span k (Set.range fun i => algebraMap K L (e i)) = w943667 k (algebraMap K L x) n := by
  rw [← w420521 k L hx n, ← he]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨e i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := Submodule.mem_map_of_mem (f := (IsScalarTower.toAlgHom F K L).toLinearMap) hy
    rw [Submodule.map_span, ← Set.range_comp] at hy'
    exact Submodule.span_le_restrictScalars F k _ hy'

end w439130.w250134
