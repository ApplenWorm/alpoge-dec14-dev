module
public import P.M69482
public import P.M93000
public import P.M91246
public import P.M08502
public import P.M63585

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

private lemma w767824 {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    (f : A →+ C) (g : B →+ C) (hg : Function.Injective g) (h : ∀ a, f a ∈ g.range) :
    ∃ φ : A →+ B, ∀ a, g (φ a) = f a := by
  choose φ hφ using fun a ↦ AddMonoidHom.mem_range.1 (h a)
  refine ⟨{ toFun := φ, map_zero' := hg ?_, map_add' := fun a b ↦ hg ?_ }, hφ⟩
  · rw [hφ, map_zero, map_zero]
  · rw [hφ, map_add f, map_add g, hφ, hφ]

open Classical in
private lemma w090636 {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ f.range) (hy : y ∈ f.range) :
    ∃ T, w565881 f h T = .some x y hxy := by
  obtain ⟨a, rfl⟩ := RingHom.mem_range.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_range.1 hy
  subst h
  obtain ⟨_, e⟩ := w038762 f rfl ((W.toAffine.map_nonsingular f.injective a b).1 hxy)
  exact ⟨_, e⟩

open Classical in
private lemma w497985 {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V)
    (hF : w513139) {L : PeriodPair} (hL : w266749 V L) {Q : W.toAffine.Point}
    {w : ℂ} (hw : w ∉ L.lattice) (hQ : w565881 f h Q = w778996 V L w) :
    f (w612997 Q) = w204964 V L w := by
  obtain ⟨hns, e⟩ := w251174 hF hL hw
  rw [e] at hQ
  cases Q with
  | zero =>
    have h0 : w565881 f h (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hQ.symm.trans h0)).elim
  | some x y hxy =>
    obtain ⟨_, e'⟩ := w038762 f h hxy
    exact (Point.some.inj (e'.symm.trans hQ)).1

open Classical in
private lemma w082700 (hU : w778656) (hF : w513139)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : w266749 (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : ∃ T, w565881 ι h T = w778996 _ L t := by
  by_cases w262778 : t ∈ L.lattice
  · exact ⟨0, (map_zero _).trans ((w827381 hF hL t).2 w262778).symm⟩
  obtain ⟨hns, e⟩ := w251174 hF hL w262778
  rw [← nsmul_eq_mul] at ht
  have w683593 : n • w778996 (W.map σ) L t = 0 :=
    (map_nsmul (w691310 hF hL) n t).symm.trans ((w827381 hF hL _).2 ht)
  rw [e] at w683593 ⊢
  obtain ⟨hx, hy⟩ := w216671 hU hF W σ hΔ hn hns w683593
  exact w090636 ι h hns (w019208 ι hx)
    (w019208 ι hy)

open Classical in
private lemma w543355 {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) (τ : ℂ ≃+* ℂ)
    (hτ : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hg : ∀ x, τ (ι x) = ι (g x)) (P : w316265 W) :
    w565881 ι h (w465311 W g P) = w565881 (τ : ℂ →+* ℂ) hτ (w565881 ι h P) := by
  cases P with
  | zero =>
    change w565881 ι h (w465311 W g 0) = w565881 (τ : ℂ →+* ℂ) hτ (w565881 ι h 0)
    simp only [map_zero]
  | some x y hxy =>
    obtain ⟨hQ, w137746⟩ : ∃ hQ, w465311 W g (.some x y hxy) = .some (g x) (g y) hQ :=
      ⟨_, Point.map_some _ hxy⟩
    obtain ⟨h₁, e₁⟩ := w038762 ι h hxy
    obtain ⟨h₂, e₂⟩ := w038762 (τ : ℂ →+* ℂ) hτ h₁
    obtain ⟨h₃, e₃⟩ := w038762 ι h hQ
    rw [w137746, e₁, e₂, e₃]
    simp only [RingEquiv.coe_toRingHom, hg]

open Classical in
theorem w480134 (hU : w778656) (hF : w513139) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : w266749 (W₁.map σ) L₁)
    (hL₂ : w266749 (W₂.map σ) L₂) {α : F} (hα : α ≠ 0)
    (hmul : ∀ ω ∈ L₁.lattice, σ α * ω ∈ L₂.lattice) :
    ∃ (φ : w316265 W₁ →+ w316265 W₂) (S : Finset (w316265 W₁)),
      (∀ T, T ∈ S ↔ T ≠ 0 ∧ φ T = 0) ∧
      (∀ g P, φ (w465311 W₁ g P) = w465311 W₂ g (φ P)) ∧
      ∀ P, φ P ≠ 0 → (∀ T ∈ S, w612997 P ≠ w612997 T) ∧
        w612997 (φ P) = (algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 *
          (w612997 P + algebraMap F (AlgebraicClosure F) W₁.b₂ / 12 +
            ∑ T ∈ S, (w612997 (P + T) - w612997 T)) -
          algebraMap F (AlgebraicClosure F) W₂.b₂ / 12 := by
  obtain ⟨ι, hι⟩ : ∃ ι : AlgebraicClosure F →+* ℂ, ι.comp (algebraMap F _) = σ := by
    let : Algebra F ℂ := σ.toAlgebra
    exact ⟨_, (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).comp_algebraMap⟩
  have w419773 : ∀ a, ι (algebraMap F _ a) = σ a := fun a ↦ RingHom.congr_fun hι a
  have hW : ∀ W : WeierstrassCurve F, (W.baseChange (AlgebraicClosure F)).map ι = W.map σ :=
    fun W ↦ by rw [WeierstrassCurve.baseChange, map_map, hι]
  have h₁ := hW W₁
  have h₂ := hW W₂
  have w062385 := w616696 ι h₁
  have w058902 := w616696 ι h₂
  obtain ⟨Ψ, hΨ⟩ := w812011 hF hL₁ hL₂ hmul
  have hβ : IsAlgebraic ℚ (σ α) := (Algebra.IsAlgebraic.isAlgebraic α).algHom σ.toRatAlgHom
  obtain ⟨φ, hφ⟩ := w767824 (Ψ.comp (w565881 ι h₁)) (w565881 ι h₂) w058902
    (w405787 hU hF W₁ W₂ hΔ₁ σ ι h₁ h₂ hL₁ hL₂ hβ hmul hΨ)
  simp only [AddMonoidHom.comp_apply] at hφ
  have w814361 : σ α ≠ 0 := (map_ne_zero σ).2 hα
  obtain ⟨L', hL', -, -, -⟩ := w577245 L₂ w814361
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := w444162 hle
  obtain ⟨n, hn, w000006⟩ := w633071 hle
  have w441061 : ∀ P z, w565881 ι h₁ P = w778996 _ L₁ z → (φ P = 0 ↔ z ∈ L'.lattice) := by
    intro P z hz
    rw [← map_eq_zero_iff _ w058902, hφ, hz, hΨ, w827381 hF hL₂, hL']
  have w963259 : ∀ z t, z - t ∈ L₁.lattice →
      w778996 (W₁.map σ) L₁ z = w778996 _ L₁ t := by
    intro z t h
    have e := w078145 hF hL₁ (z - t) t
    rwa [sub_add_cancel, (w827381 hF hL₁ _).2 h, zero_add] at e
  have : Nonempty (w316265 W₁) := ⟨0⟩
  choose! T hT using fun t (ht : t ∈ s) ↦
    w082700 hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (w000006 t (hs.2.1 t ht).1)
  have w249976 : Set.InjOn T s := by
    intro t ht t' ht' e
    apply hs.2.2.1 t ht t' ht'
    have e₂ : w778996 (W₁.map σ) L₁ t = w778996 _ L₁ t' := by
      rw [← hT t ht, ← hT t' ht', e]
    rw [← w827381 hF hL₁]
    have e₃ := w078145 hF hL₁ (t - t') t'
    rw [sub_add_cancel, e₂] at e₃
    exact add_right_cancel (e₃.symm.trans (zero_add _).symm)
  have hS : ∀ Q, Q ∈ s.image T ↔ Q ≠ 0 ∧ φ Q = 0 := by
    intro Q
    constructor
    · intro hQ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      refine ⟨fun h0 ↦ (hs.2.1 t ht).2 ?_, (w441061 _ t (hT t ht)).2 (hs.2.1 t ht).1⟩
      rw [← w827381 hF hL₁, ← hT t ht, h0, map_zero]
    · rintro ⟨h0, w018247⟩
      obtain ⟨z, hz⟩ := w803032 hF hL₁ (w565881 ι h₁ Q)
      have w799983 := (w441061 Q z hz.symm).1 w018247
      rcases hs.2.2.2 z w799983 with hz₁ | ⟨t, ht, hzt⟩
      · exact absurd (w062385 (by rw [← hz, (w827381 hF hL₁ z).2 hz₁, map_zero]))
          h0
      · exact Finset.mem_image.2 ⟨t, ht, w062385 (by rw [hT t ht, ← hz, w963259 z t hzt])⟩
  have w510147 : ∀ Q ∈ s.image T, -Q ∈ s.image T := by
    intro Q hQ
    rw [hS] at hQ ⊢
    exact ⟨neg_ne_zero.2 hQ.1, by rw [map_neg, hQ.2, neg_zero]⟩
  refine ⟨φ, s.image T, hS, ?_, ?_⟩
  ·
    intro g P
    have : CharZero (AlgebraicClosure F) := ι.charZero
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
    obtain ⟨τ, hτ⟩ := w081133 ι (ι.comp (g : AlgebraicClosure F →+* _))
    have w850144 : ∀ a, τ (σ a) = σ a := fun a ↦ by
      rw [← w419773, hτ, RingHom.comp_apply]
      exact congrArg ι (g.commutes a)
    have w727537 : ∀ W : WeierstrassCurve F, (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W ↦ by
      rw [map_map]
      congr 1
      ext a
      simp [w850144]
    have w795795 : ∀ z, Ψ (w778996 _ L₁ z) = w778996 _ L₂ (τ (σ α) * z) := by
      rw [w850144]
      exact hΨ
    have key := w804088 hF τ (w727537 W₁) (w727537 W₂) hL₁ hL₂ hmul hΨ w795795
    have hg : ∀ x, τ (ι x) = ι (g x) := fun x ↦ hτ x
    apply w058902
    rw [hφ, w543355 W₁ σ ι h₁ τ (w727537 W₁) g hg, ← key, ← hφ,
      w543355 W₂ σ ι h₂ τ (w727537 W₂) g hg]
  ·
    intro P hP
    obtain ⟨z, hz⟩ := w803032 hF hL₁ (w565881 ι h₁ P)
    have w799983 : z ∉ L'.lattice := fun h ↦ hP ((w441061 P z hz.symm).2 h)
    have hz₁ : z ∉ L₁.lattice := fun h ↦ w799983 (hle h)
    have hxP := w497985 ι h₁ hF hL₁ hz₁ hz.symm
    have w254762 : ∀ t ∈ s, ι (w612997 (T t)) = w204964 (W₁.map σ) L₁ t := fun t ht ↦
      w497985 ι h₁ hF hL₁ (hs.2.1 t ht).2 (hT t ht)
    have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
      w799983 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
    have w236666 : ∀ t ∈ s, ι (w612997 (P - T t)) = w204964 (W₁.map σ) L₁ (z - t) := by
      intro t ht
      refine w497985 ι h₁ hF hL₁ (hzt t ht) ?_
      rw [map_sub, hT t ht, ← hz, sub_eq_iff_eq_add, ← w078145 hF hL₁, sub_add_cancel]
    refine ⟨fun Q hQ hx ↦ ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      have e : L₁.weierstrassP z = L₁.weierstrassP t := by
        have e' := congrArg ι hx
        rw [hxP, w254762 t ht, w204964, w204964] at e'
        exact sub_left_injective e'
      rcases (hF L₁).2 z hz₁ t (hs.2.1 t ht).2 e with h | h
      · exact w799983 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
      · exact w799983 (by simpa using sub_mem (hle h) (hs.2.1 t ht).1)
    · apply ι.injective
      have w419629 : σ α * z ∉ L₂.lattice := fun h ↦ w799983 ((hL' z).2 h)
      have hx₂ : ι (w612997 (φ P)) = w204964 (W₂.map σ) L₂ (σ α * z) :=
        w497985 ι h₂ hF hL₂ w419629 (by rw [hφ, ← hz, hΨ])
      have hsym : ∑ Q ∈ s.image T, w612997 (P + Q) = ∑ Q ∈ s.image T, w612997 (P - Q) :=
        Finset.sum_nbij' (fun Q ↦ -Q) (fun Q ↦ -Q) w510147 w510147 (fun Q _ ↦ neg_neg Q)
          (fun Q _ ↦ neg_neg Q) (fun Q _ ↦ by rw [sub_neg_eq_add])
      have hsum : ∑ t ∈ s, (ι (w612997 (P - T t)) - ι (w612997 (T t))) =
          ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [w236666 t ht, w254762 t ht, w204964, w204964]; ring
      rw [Finset.sum_sub_distrib, hsym, ← Finset.sum_sub_distrib, Finset.sum_image w249976, hx₂]
      simp only [map_sub, map_mul, map_pow, map_inv₀, map_add, map_div₀, map_sum, map_ofNat, w419773,
        hxP, hsum]
      obtain ⟨w188036, -⟩ := w234534 w814361 hL' hs z
      rw [w204964, w204964, w188036, map_b₂, map_b₂]
      ring

end w387988
