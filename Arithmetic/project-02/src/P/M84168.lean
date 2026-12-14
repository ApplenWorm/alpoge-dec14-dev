module
public import P.M57073
public import P.M60378
public import P.M90665
public import P.M97559
public import P.M93047
public import P.M68119
public import P.M31618
public import P.M07333

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Module MvPolynomial w439130.V.w618655

namespace w932462

private theorem w238811 {S : w192698} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.w534570 g θ) :
    S.w534570 g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, w611074, w741145⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, w611074.mono h, w741145⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem w622456 {S : w192698} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.v294081 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.w470033 g δ o b T) : S.w470033 g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩



theorem v738331 {S : w192698} {L : Type} [Field L] [Algebra S.k L] (σ : L ≃ₐ[S.k] L) (a : S.G.v294081 L) :
    S.G.map S.homogeneous (σ.symm : L →ₐ[S.k] L) (S.G.map S.homogeneous (σ : L →ₐ[S.k] L) a) = a := by
  rw [S.G.v708928 S.homogeneous]
  refine w473788.v294081.v753664.ext (S.G.w508735 S.homogeneous _ (w473788.v294081.w627354 a)) ?_
  convert w473788.v294081.w627354 a using 1
  funext l
  simp

theorem w361554 {S : w192698} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.v294081 Ω} {ξ : Fin (S.r + 1) → Ω} (hP : P.v753664 ξ) (σ : Ω ≃ₐ[S.k] Ω) (hσ : ∀ l, σ (ξ l) = ξ l)
    (s : S.G.v294081 S.E) (τ : S.E ≃ₐ[S.k] S.E) :
    S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (P - S.const Ω (S.v089970 τ s)) =
      P - S.const Ω (S.v089970 (σ.restrictNormal S.E * τ) s) := by
  have hP' : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) P = P := by
    refine w473788.v294081.v753664.ext (S.G.w508735 S.homogeneous _ hP) ?_
    convert hP using 1
    funext l
    exact hσ l
  have hc : (σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
      (IsScalarTower.toAlgHom S.k S.E Ω).comp (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) :=
    AlgHom.ext fun e => (σ.restrictNormal_commutes S.E e).symm
  rw [map_sub, hP', S.w963817, Module.End.mul_apply]
  congr 1
  change S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
    S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) (S.G.map S.homogeneous
      (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) _)
  rw [S.G.v708928 S.homogeneous, S.G.v708928 S.homogeneous, hc]


theorem w885476 {S : w192698} {L : Type} [Field L] [Algebra S.k L] {a : S.G.v294081 L}
    {x y : Fin (S.r + 1) → L} {o : Fin (S.r + 1)} (hx : a.v753664 x) (hy : a.v753664 y) (hxo : x o = 1) (hyo : y o = 1) :
    x = y := by
  obtain ⟨u, -, rfl⟩ := hx.w317189 hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

private theorem w153573 {S : w192698} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (A B : S.G.v294081 K) :
    S.w911943 D (A - B) = S.w911943 D A - S.w911943 D B := by
  funext a
  simp [w192698.w911943, map_sub]

private theorem w775851 {S : w192698} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (p : S.G.v294081 S.E) : S.w911943 D (S.const K p) = 0 := by
  obtain ⟨o, x, ho, hx⟩ := w473788.v294081.w940428 S.homogeneous p
  have hm := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) hx
  have hfo : S.ω.w402805 o fun l => (IsScalarTower.toAlgHom S.k S.E K) (x l) :=
    ⟨ho.1, show (IsScalarTower.toAlgHom S.k S.E K) (x o) = 1 by rw [ho.2.1, map_one],
      fun j => by rw [w883088.w075495, ho.2.2 j, map_zero]⟩
  funext b
  change S.G.v489398 S.homogeneous b (D.restrictScalars S.k) (S.G.map S.homogeneous _ p) = 0
  rw [S.G.w326862 S.homogeneous b _ hm hfo]
  simp [w473788.v080867]

private theorem w782498 (hAC : w578328) {S : w192698} {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P δ ε : S.G.v294081 Ω} {H : AddSubgroup (S.G.v294081 S.E)}
    (hH : S.w213036 δ = H) (w158879 : H ≤ S.w885065 P) (hε : δ.w440010 S.E ε) : S.w788159 P ε := by
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.w057218 P
  have hst : S.w885065 P = S.w885065 P₀ := by
    rw [← hP₀, w192698.w885065, w192698.w885065, S.w052213]
  have w005232 : S.w785189 (S.w885065 P₀) ε := by
    have h1 := (S.w223748 δ ε).2 hε
    rw [hH] at h1
    intro q e hq w307406
    exact h1 q e hq fun p hp => w307406 p (hst ▸ w158879 hp)
  have key : S.w788159 (S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀) ε := by
    simpa only [w192698.w788159, S.w791428] using hAC S K₀ Ω P₀ ε hgen w005232
  rwa [hP₀] at key

private theorem w101362 {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} {m : ℕ} {x : C}
    (h : w854558 m (fun i => algebraMap C Ω (u i)) (algebraMap C Ω x)) : w854558 m u x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  rw [map_zero, ← hz, w306758]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x u)) =
      fun o => o.elim (algebraMap C Ω x) fun i => algebraMap C Ω (u i) := by
    funext o
    cases o <;> rfl
  rw [e]

private theorem w137025 {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] (f : Ω →+* Ω) {u : α → C}
    {m : ℕ} {x x' : C} (h : w854558 m u x) (hx : algebraMap C Ω x' = f (algebraMap C Ω x))
    (hu : ∀ i, f (algebraMap C Ω (u i)) = algebraMap C Ω (u i)) : w854558 m u x' := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  have h1 := w306758 (f.comp (algebraMap C Ω)) (fun o => o.elim x u) H
  rw [hz, map_zero] at h1
  rw [map_zero, w306758]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x' u)) =
      fun i => (f.comp (algebraMap C Ω)) (i.elim x u) := by
    funext o
    cases o with
    | none => exact hx
    | some i => exact (hu i).symm
  rw [e]
  exact h1.symm


private theorem w963019 {G : ℕ → ℕ} (hG : w767388 G) {g r : ℕ} (hr : r + 1 ≤ g)
    (R : Fin (r + 1) → Polynomial (MvPolynomial (Fin (r + 1)) ℤ)) (hR : ∀ l, w596923 (G^[2] g) (R l)) :
    v992012 (G^[3] g) (∏ l, (R l).leadingCoeff) := by
  have h := v992012.v227210 Finset.univ (fun l => (R l).leadingCoeff) fun l _ => (hR l).2 (R l).natDegree
  refine h.mono ?_
  rw [Finset.card_univ, Fintype.card_fin, Function.iterate_succ_apply' G 2 g]
  have hm : g ≤ G^[2] g := hG.w016201 2 g
  calc (r + 1) * G^[2] g ≤ G^[2] g * G^[2] g := Nat.mul_le_mul_right _ (hr.trans hm)
    _ ≤ (G^[2] g + 2) ^ 2 := by nlinarith
    _ ≤ (G^[2] g + 2) ^ (G^[2] g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G^[2] g) := hG.2 _

theorem w679306 {G : ℕ → ℕ} (hAC : w578328) (hG : w767388 G) (hT : v483322 G) (hRS : w810085 G)
    (w190408 : w314576 G) (w226031 : w880061 G)
    (S : w192698) (g : ℕ) (θ : S.k) (hS : S.w534570 g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.v294081 K₀) (w737203 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (w512847 : S.w470033 g Z w737203 ζ T₀) (w336062 : S.w213036 Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.v294081 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.w778601 g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, v992012 (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.v294081 S.E) (w660904 : Fin (S.r + 1) → S.E), s.v753664 w660904 →
        (∀ l, w536890 (G^[4] g) fun _ : Unit => w660904 l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.v089970 τ s)).v753664 x ∧ x w737203 = 1 ∧ aeval x q ≠ 0) →
        ∃ A : Finset (S.G.v294081 Ω), A.Nonempty ∧ A.card ≤ G^[20] g ∧
          (∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ A, S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ A) ∧
          (∀ a ∈ A, ∃ (a' : S.G.v294081 C) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C),
            a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.w402805 o' y ∧ a'.v753664 y ∧
              ∀ l, w854558 (G^[20] g) Γ.u (y l)) ∧
          (∀ a ∈ A, ∀ (D : Derivation S.E Ω Ω) i,
            ∑ b, Γ.lam i b • S.w911943 D a b = ∑ b, Γ.lam i b • S.w911943 D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.v089970 τ s)).v753664 x ∧ x w737203 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            ∀ a ∈ A, ∃ x, a.v753664 x ∧ w737083 S.ω.Λ O x := by
  classical
  obtain ⟨Q, η, H, δ, o', b, T, -, -, -, -, hδ, hH, w158879, w006139⟩ := w190408 S g θ hS Ω C P o ξ Γ
  have w839725 : g ≤ G g := (hG.v269580 g).le
  obtain ⟨R, K₁, _, _, _, κ, hR, w721173⟩ :=
    w226031 S (G g) θ (w238811 w839725 hS) K₀ Z w737203 ζ T₀ (w622456 w839725 w512847) w336062 Ω δ o' b T w006139
  have w043364 : ∀ l, w596923 (G^[2] g) (R l) := fun l => (hR l).1
  have w840286 : S.r + 1 ≤ g := by have := Γ.card; omega
  refine ⟨∏ l, (R l).leadingCoeff, w963019 hG w840286 R w043364, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => (hR l).2
  intro s w660904 hs w336925 w592256
  have hlc : ∀ x : Fin (S.r + 1) → Ω, aeval x (∏ l, (R l).leadingCoeff) ≠ 0 → ∀ l, aeval x (R l).leadingCoeff ≠ 0 :=
    fun x hx l => by
      rw [map_prod] at hx
      exact Finset.prod_ne_zero_iff.1 hx l (Finset.mem_univ _)
  set X : (S.E ≃ₐ[S.k] S.E) → S.G.v294081 Ω := fun τ => P - S.const Ω (S.v089970 τ s) with hX
  set w812906 : (S.E ≃ₐ[S.k] S.E) → Set (S.G.v294081 Ω) := fun τ =>
    {a | κ.w440010 S.E a ∧ δ.w440010 S.E (X τ - a) ∧ ∃ y, a.v753664 y ∧ y w737203 = 1}
  set w816339 : Set (S.G.v294081 Ω) := {a | ∃ τ y, a.v753664 y ∧ y w737203 = 1 ∧ ∀ x, (X τ).v753664 x → x w737203 = 1 →
    ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0}
  set A' : Set (S.G.v294081 Ω) := {a | ∃ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) ∧ ∃ τ, ∃ a₀ ∈ w812906 τ,
    a = S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a₀}
  have w377957 : ∀ τ, w812906 τ ⊆ w816339 := by
    rintro τ a ⟨w372949, w865852, y, hay, hyo⟩
    exact ⟨τ, y, hay, hyo, fun x hx hxo l => (w721173 Ω (X τ) x hx hxo).1 a y w372949 w865852 hay hyo l⟩
  have w431592 : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ w816339,
      S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ w816339 := by
    rintro σ hσ a ⟨τ, y, hay, hyo, w432456⟩
    have w068256 := w361554 Γ.w994966 σ hσ s
    have w159333 : ∀ τ', S.G.map S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω)
        (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (X τ')) = X τ' := fun τ' => v738331 σ _
    refine ⟨σ.restrictNormal S.E * τ, fun l => σ (y l), S.G.w508735 S.homogeneous (σ : Ω →ₐ[S.k] Ω) hay,
      by simp [hyo],
      fun x hx hxo l => ?_⟩
    have hx' : (X τ).v753664 fun l => σ.symm (x l) := by
      rw [← w159333 τ, w068256 τ]
      exact S.G.w508735 S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω) hx
    have e : (σ : Ω →+* Ω).comp
        (aeval (fun l => σ.symm (x l)) : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom =
          (aeval x : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp
      · intro i
        simp
    have h0 := congrArg (σ : Ω →+* Ω) (w432456 _ hx' (by simp [hxo]) l)
    rw [map_zero, Polynomial.hom_eval₂, e] at h0
    exact h0
  have w836841 : A' ⊆ w816339 := by
    rintro _ ⟨σ, hσ, τ, a₀, ha₀, rfl⟩
    exact w431592 σ hσ a₀ (w377957 τ ha₀)
  obtain ⟨w400065, w979978⟩ : w816339.Finite ∧ w816339.ncard ≤ G^[20] g := by
    obtain ⟨U, hUc, hU⟩ := w810043 P hs w336925 w737203 R (fun l => (w043364 l).1) fun τ => by
      obtain ⟨x, hx, hxo, hq⟩ := w592256 τ
      exact ⟨x, hx, hxo, hlc x hq⟩
    let f : S.G.v294081 Ω → Fin (S.r + 1) → Ω := fun a =>
      if h : ∃ y, a.v753664 y ∧ y ∈ U then Classical.choose h else 0
    have hf : ∀ a ∈ w816339, a.v753664 (f a) ∧ f a ∈ U := by
      rintro a ⟨τ, y, hay, -, w432456⟩
      have h : ∃ y, a.v753664 y ∧ y ∈ U := ⟨y, hay, hU τ y w432456⟩
      simp only [f, dif_pos h]
      exact Classical.choose_spec h
    have hmaps : Set.MapsTo f w816339 U := fun a ha => (hf a ha).2
    have hinj : Set.InjOn f w816339 := fun a ha a' ha' e =>
      w473788.v294081.v753664.ext (hf a ha).1 (e ▸ (hf a' ha').1)
    refine ⟨Set.Finite.of_injOn hmaps hinj U.finite_toSet,
      (Set.ncard_le_ncard_of_injOn f hmaps hinj U.finite_toSet).trans ?_⟩
    rw [Set.ncard_coe_finset]
    exact hUc.trans (w698522 hG w840286)
  have w899376 : A'.Finite := w400065.subset w836841
  have w994144 : (w812906 1).Nonempty := by
    obtain ⟨x, hx, hxo, hq⟩ := w592256 1
    obtain ⟨a, y, w372949, w865852, hay, hyo⟩ := (w721173 Ω (X 1) x hx hxo).2 inferInstance (hlc x hq)
    exact ⟨a, w372949, w865852, y, hay, hyo⟩
  have w700734 : ∀ τ, (w812906 τ).Finite := fun τ => w400065.subset (w377957 τ)
  have hPQ : P = δ + S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by rw [hδ]; abel
  have w032725 : S.w785189 (H : Set (S.G.v294081 S.E)) δ := by
    have h1 := (S.w223748 δ δ).2 fun _ _ _ h => h
    rwa [hH] at h1
  have w803591 : ∀ h ∈ H, h ∈ S.w885065 δ := fun h hh => (S.w594019 δ h).2 fun p hp => by
    rw [hH] at hp ⊢
    exact H.add_mem hp hh
  have hstab : ∀ τ (φ : Ω ≃ₐ[C] Ω), ∀ a ∈ w812906 τ,
      S.G.map S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) a ∈ w812906 τ := by
    rintro τ φ a ⟨w372949, w865852, y, hay, hyo⟩
    set w163392 : Ω →ₐ[S.E] Ω := (φ : Ω →ₐ[C] Ω).restrictScalars S.E with w730344
    refine ⟨w372949.trans (w473788.v294081.w068481 (AlgHom.id S.E Ω) Function.injective_id w163392 a.1.rep
      (w473788.v294081.w627354 a) (S.G.w508735 S.homogeneous (w163392.restrictScalars S.k) (w473788.v294081.w627354 a))),
      ?_, fun l => φ (y l), S.G.w508735 S.homogeneous (w163392.restrictScalars S.k) hay, by simp [hyo]⟩
    have hε : S.w785189 (H : Set (S.G.v294081 S.E)) (X τ - a) := by
      have h1 := (S.w223748 δ _).2 w865852
      rwa [hH] at h1
    have w005232 : S.w785189 (S.w885065 δ) (X τ - a - δ) := by
      intro q e hq w307406
      exact w683122.w946499 S H hε w032725 q e hq fun p hp => w307406 p (w803591 p hp)
    have key := w578328.w876865 S δ (X τ - a - δ) w005232 (AlgHom.id S.E Ω) w163392
    have w759487 : S.G.map S.homogeneous ((AlgHom.id S.E Ω).restrictScalars S.k) δ = δ :=
      w473788.v294081.v753664.ext (S.G.w508735 S.homogeneous _ (w473788.v294081.w627354 δ)) (w473788.v294081.w627354 δ)
    have w437163 : S.G.map S.homogeneous (w163392.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by
      have e : (w163392.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k C Ω) = IsScalarTower.toAlgHom S.k C Ω :=
        AlgHom.ext fun c => φ.commutes c
      rw [S.G.v708928 S.homogeneous, e]
    have w834384 : S.G.map S.homogeneous (w163392.restrictScalars S.k) (S.const Ω (S.v089970 τ s)) =
        S.const Ω (S.v089970 τ s) := by
      change S.G.map S.homogeneous (w163392.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _
      have e : (w163392.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
          IsScalarTower.toAlgHom S.k S.E Ω := AlgHom.ext fun e => w163392.commutes e
      rw [S.G.v708928 S.homogeneous, e]
    rw [w759487, map_sub, map_sub] at key
    convert key using 1
    simp only [hX]
    rw [map_sub, w834384, hPQ, map_add, w437163]
    abel
  have w257393 : ∀ τ, ∀ a ∈ w812906 τ, ∃ (a' : S.G.v294081 C) (y : Fin (S.r + 1) → C),
      a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.w402805 w737203 y ∧ a'.v753664 y ∧
        ∀ l, w854558 (G^[20] g) Γ.u (y l) := by
    intro τ a ha
    obtain ⟨w372949, w865852, y, hay, hyo⟩ := ha
    let c : S.G.v294081 Ω → Fin (S.r + 1) → Ω := fun a' =>
      if h : ∃ y', a'.v753664 y' ∧ y' w737203 = 1 then Classical.choose h else 0
    have hc : ∀ a' y', a'.v753664 y' → y' w737203 = 1 → c a' = y' := fun a' y' h1 h2 => by
      have h : ∃ y', a'.v753664 y' ∧ y' w737203 = 1 := ⟨y', h1, h2⟩
      simp only [c, dif_pos h]
      exact w885476 (Classical.choose_spec h).1 h1 (Classical.choose_spec h).2 h2
    have w567796 : ∀ l, y l ∈ (algebraMap C Ω).range := fun l => by
      refine w310009 Γ.u Γ.closure (y l) (((w700734 τ).image fun a' => c a' l).subset ?_)
      rintro _ ⟨φ, rfl⟩
      refine ⟨_, hstab τ φ a ⟨w372949, w865852, y, hay, hyo⟩, ?_⟩
      show c _ l = φ (y l)
      rw [hc _ (fun l => φ (y l))
        (S.G.w508735 S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) hay) (by simp [hyo])]
    choose y' hy' using w567796
    have hι := (algebraMap C Ω).injective
    have w315725 : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (y' l) = y l := fun l => hy' l
    have w835440 : S.ω.w402805 w737203 y' := ⟨w512847.1.1, hι (by rw [hy', hyo, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← w883088.w075495]
      simp only [w315725]
      exact hay.v754373 S.homogeneous i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : S.G.v294081 C, a'.v753664 y' :=
      w473788.v294081.w345183 S.homogeneous w835440.2.2 ⟨w737203, w512847.1.1, by rw [w835440.2.1]; exact one_ne_zero⟩
    have w428092 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a').v753664 y := by
      have h1 := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha'
      simp only [w315725] at h1
      exact h1
    obtain ⟨x, hx, hxo, hq⟩ := w592256 τ
    have w479874 : (S.v089970 τ s).v753664 fun l => τ (w660904 l) := S.G.w508735 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hs
    refine ⟨a', y', w473788.v294081.v753664.ext hay w428092, w835440, ha', fun l => ?_⟩
    have h := w770658 hG hT hRS hS Γ w479874 (fun l => w598539 τ (w336925 l)) hx hxo (R l) (w043364 l)
      (hlc x hq l) ((w721173 Ω (X τ) x hx hxo).1 a y w372949 w865852 hay hyo l) ((Γ.closure (y l)).1 ⟨y' l, hy' l⟩)
    rw [← hy' l] at h
    exact (w101362 h).mono (hG.w324033 (by norm_num) le_rfl)
  have w118526 : ∀ τ, ∀ a ∈ w812906 τ, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.w911943 D a b = ∑ b, Γ.lam i b • S.w911943 D P b := by
    rintro τ a ⟨-, w865852, -⟩ D i
    have h1 : ∑ b, Γ.lam i b • S.w911943 D (X τ - a) b = 0 :=
      w782498 hAC hH w158879 w865852 (Γ.lam i) (fun v w573381 => (Γ.constant v).2 w573381 i) D
    have e : a = P - S.const Ω (S.v089970 τ s) - (X τ - a) := by simp [hX]
    rw [e, w153573, w153573, w775851]
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, smul_sub, Finset.sum_sub_distrib, h1]
  have w225449 : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ (a' : S.G.v294081 C) (o' : Fin (S.r + 1))
      (y : Fin (S.r + 1) → C), S.ω.w402805 o' y → a'.v753664 y → (∀ l, w854558 (G^[20] g) Γ.u (y l)) →
      ∃ (a'' : S.G.v294081 C) (y' : Fin (S.r + 1) → C),
        S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a') =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a'' ∧ S.ω.w402805 o' y' ∧ a''.v753664 y' ∧
          ∀ l, w854558 (G^[20] g) Γ.u (y' l) := by
    intro σ hσ a' o' y hy w548747 w336925
    have hu : ∀ i, σ (algebraMap C Ω (Γ.u i)) = algebraMap C Ω (Γ.u i) := fun i => by
      obtain ⟨p₁, p₂, -, -, h0, he⟩ := Γ.quot i
      have hw : ∀ f : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
          σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
            aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f := fun f => by
        rw [show σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
          (σ : Ω →+* Ω) (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) from rfl,
          w306758]
        have e : (fun j : Option (Fin (S.r + 1)) => (σ : Ω →+* Ω) (j.elim (algebraMap S.k Ω θ) ξ)) =
            fun j => j.elim (algebraMap S.k Ω θ) ξ := by
          funext j
          cases j with
          | none => exact σ.commutes θ
          | some l => exact hσ l
        rw [e]
      have h1 := congrArg σ he
      rw [map_mul, hw, hw] at h1
      exact mul_left_cancel₀ h0 (h1.trans he.symm)
    have hfix : ∀ z ∈ gen (fun i => algebraMap C Ω (Γ.u i)), σ z = z := by
      intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hu i
      | algebraMap x => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    let σ' : Ω →ₐ[gen (fun i => algebraMap C Ω (Γ.u i))] Ω :=
      { (σ : Ω →+* Ω) with commutes' := fun r => hfix r r.2 }
    have w567796 : ∀ l, σ (algebraMap C Ω (y l)) ∈ (algebraMap C Ω).range := fun l =>
      (Γ.closure _).2 (((Γ.closure _).1 ⟨y l, rfl⟩).algHom σ')
    choose z hz using w567796
    have hι := (algebraMap C Ω).injective
    have w808970 : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (z l) =
        ((σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k C Ω)) (y l) := fun l => hz l
    have w100591 : S.ω.w402805 o' z := ⟨hy.1, hι (by rw [hz, hy.2.1, map_one, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← w883088.w075495]
      simp only [w808970]
      rw [w883088.w075495, hy.2.2 i, map_zero])⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : S.G.v294081 C, a''.v753664 z :=
      w473788.v294081.w345183 S.homogeneous w100591.2.2 ⟨o', w100591.1, by rw [w100591.2.1]; exact one_ne_zero⟩
    refine ⟨a'', z, ?_, w100591, ha'', fun l => w137025 (σ : Ω →+* Ω) (w336925 l) (hz l) hu⟩
    refine w473788.v294081.v753664.ext (S.G.w508735 S.homogeneous _ (S.G.w508735 S.homogeneous _ w548747)) ?_
    have h1 := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha''
    simp only [w808970] at h1
    exact h1
  have hint : ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
      (∀ τ, ∃ x, (X τ).v753664 x ∧ x w737203 = 1 ∧ aeval x (∏ l, (R l).leadingCoeff) ≠ 0 ∧ (∀ l, x l ∈ O) ∧
        (aeval x (∏ l, (R l).leadingCoeff))⁻¹ ∈ O) →
      ∀ a ∈ w816339, ∃ x, a.v753664 x ∧ w737083 S.ω.Λ O x := by
    rintro O - w598588 a ⟨τ, y, hay, hyo, w432456⟩
    obtain ⟨x, hx, hxo, w190203, w538510, w966650⟩ := w598588 τ
    have w515693 : ∀ f : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x f ∈ O := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => simpa using O.toSubring.intCast_mem c
      | add f f' hf hf' => rw [map_add]; exact O.add_mem _ _ hf hf'
      | mul_X f i hf => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hf (w538510 i)
    have w713276 : ∀ j, aeval x (R j).leadingCoeff ≠ 0 := hlc x w190203
    have w834338 : ∀ l, (aeval x (R l).leadingCoeff)⁻¹ ∈ O := fun l => by
      have hm := Finset.mul_prod_erase Finset.univ (fun j => aeval x (R j).leadingCoeff) (Finset.mem_univ l)
      have hpe : ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => w713276 j
      have e : (aeval x (R l).leadingCoeff)⁻¹ = (aeval x (∏ l, (R l).leadingCoeff))⁻¹ *
          ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff := by
        rw [map_prod, ← hm, mul_inv, mul_assoc, inv_mul_cancel₀ hpe, mul_one]
      rw [e]
      exact O.mul_mem _ _ w966650 (O.toSubring.prod_mem fun j _ => w515693 _)
    have w598112 : ∀ l, y l ∈ O := fun l => by
      have hlm : ((R l).map (aeval x).toRingHom).leadingCoeff = aeval x (R l).leadingCoeff :=
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (w713276 l)
      refine w096854 O ((R l).map (aeval x).toRingHom) (fun k => ?_) (by rw [hlm]; exact w834338 l)
        (by rw [hlm]; exact w713276 l) ?_
      · rw [Polynomial.coeff_map]
        exact w515693 _
      · rw [Polynomial.eval_map]
        exact w432456 x hx hxo l
    exact ⟨y, hay, w737203, w512847.1.1, by rw [hyo]; exact one_ne_zero, fun l => by rw [hyo, div_one]; exact w598112 l⟩
  have hrefl : ∀ a : S.G.v294081 Ω, S.G.map S.homogeneous ((AlgEquiv.refl : Ω ≃ₐ[S.k] Ω) : Ω →ₐ[S.k] Ω) a = a :=
    fun a => w473788.v294081.v753664.ext (S.G.w508735 S.homogeneous _ (w473788.v294081.w627354 a))
      (w473788.v294081.w627354 a)
  refine ⟨w899376.toFinset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := w994144
    exact ⟨a, w899376.mem_toFinset.2 ⟨AlgEquiv.refl, fun _ => rfl, 1, a, ha, (hrefl a).symm⟩⟩
  · rw [← Set.ncard_eq_toFinset_card A' w899376]
    exact (Set.ncard_le_ncard w836841 w400065).trans w979978
  · intro σ hσ a ha
    rw [w899376.mem_toFinset] at ha ⊢
    obtain ⟨σ', hσ', τ, a₀, ha₀, rfl⟩ := ha
    refine ⟨σ'.trans σ, fun l => by simp [hσ', hσ], τ, a₀, ha₀, ?_⟩
    rw [S.G.v708928 S.homogeneous]
    rfl
  · intro a ha
    rw [w899376.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    obtain ⟨a', y, rfl, hy, w548747, w336925⟩ := w257393 τ a₀ ha₀
    obtain ⟨a'', y', e, hy', w402893, w952550⟩ := w225449 σ hσ a' w737203 y hy w548747 w336925
    exact ⟨a'', w737203, y', e, hy', w402893, w952550⟩
  · intro a ha D i
    rw [w899376.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    exact w539621 Γ σ hσ a₀ (w118526 τ a₀ ha₀) D i
  · intro O hO w598588 a ha
    exact hint O hO w598588 a (w836841 (w899376.mem_toFinset.1 ha))

end w932462

end w387988.w430892
