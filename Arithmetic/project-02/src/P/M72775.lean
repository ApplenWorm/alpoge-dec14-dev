module
public import P.M60378
public import P.M59692

@[expose] public section

noncomputable section
namespace w387988.w430892.w374319
open MvPolynomial

section Endomorphism
variable {W : Type} [AddCommGroup W] (H : AddSubgroup W) {g : Module.End ℤ W}

theorem w878338 (hg : ∀ h ∈ H, g h ∈ H) (n : ℕ) {h : W} (hh : h ∈ H) : (g ^ n) h ∈ H := by
  induction n with
  | zero => simpa using hh
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hg _ ih

theorem w310556 (hg : ∀ h ∈ H, g h ∈ H) (p : Polynomial ℤ) {h : W} (hh : h ∈ H) :
    Polynomial.aeval g p h ∈ H := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact H.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact H.zsmul_mem (w878338 H hg n hh) a

theorem w786900 {x : W} (h : g x = x) (n : ℕ) : (g ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, h, ih]

theorem w391498 (hg : ∀ h ∈ H, g h ∈ H) {x c : W} (hx : g x - x - c ∈ H) (N : ℕ) :
    (g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c ∈ H := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (g ^ (N + 1)) x - x - ∑ i ∈ Finset.range (N + 1), (g ^ i) c =
        (g ^ N) (g x - x - c) + ((g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c) := by
      rw [Finset.sum_range_succ, pow_succ, Module.End.mul_apply, map_sub, map_sub]
      abel
    rw [e]
    exact H.add_mem (w878338 H hg N hx) ih

theorem w725874 (hg : ∀ h ∈ H, g h ∈ H) {x x₀ c : W} (hx : g x - x - c ∈ H) (hx₀ : g x₀ - x₀ - c ∈ H)
    {N : ℕ} (hN : (g ^ N) x₀ = x₀) : (g ^ N) x - x ∈ H := by
  convert H.sub_mem (w391498 H hg hx N) (w391498 H hg hx₀ N) using 1
  rw [hN]
  abel

theorem w198041 (hg : ∀ h ∈ H, g h ∈ H) {x : W} {M : ℕ} (hx : (g ^ M) x - x ∈ H) (k : ℕ) :
    (g ^ (M * k)) x - x ∈ H := by
  have h := w391498 H (fun h hh => w878338 H hg M hh) (x := x) (c := 0) (by simpa using hx) k
  simpa [← pow_mul] using h

theorem w630581 (hg : ∀ h ∈ H, g h ∈ H) {Φ a b : Polynomial ℤ} {M : ℕ} {R : ℤ}
    (hab : a * Φ + b * (Polynomial.X ^ M - 1) = Polynomial.C R) {u : W} (h₁ : Polynomial.aeval g Φ u ∈ H)
    (h₂ : (g ^ M) u - u ∈ H) : R • u ∈ H := by
  have e := congrArg (fun p => Polynomial.aeval g p u) hab
  simp only [map_add, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
    Module.algebraMap_end_apply] at e
  rw [← e]
  exact H.add_mem (w310556 H hg a h₁) (by rw [← map_sub]; exact w310556 H hg b h₂)

end Endomorphism

variable (S : w192698)

theorem w759367 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    {P : S.G.v294081 K} {A : Set (S.G.v294081 S.E)} (h : S.w486858 P A) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  obtain ⟨o, -, ho⟩ := (w473788.v294081.w627354 P).v283658
  apply ho
  have := h.2 (X o) 1 (isHomogeneous_X _ _) (by simp [hA])
  simpa using this

theorem w752597 (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.v294081 S.E) : S.v089970 τ⁻¹ (S.v089970 τ p) = p := by
  rw [← Module.End.mul_apply, ← S.w963817, inv_mul_cancel, S.v834731, Module.End.one_apply]

theorem w257732 (O : ValuationSubring S.E) (a : S.G.v294081 S.E) :
    S.Integral O a ↔ ∃ x, a.v753664 x ∧ ∃ o, S.ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O := by
  constructor
  · rintro ⟨x, hx, w538510, o, ho, w573381⟩
    have hxo : x o ≠ 0 := fun h => by simp [h] at w573381
    refine ⟨x, hx, o, ho, hxo, fun l => (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_div₀, w573381, div_one]
    exact (O.valuation_le_one_iff _).2 (w538510 l)
  · rintro ⟨x, hx, o, ho, hxo, hr⟩
    refine ⟨(x o)⁻¹ • x, hx.smul (inv_ne_zero hxo), fun l => ?_, o, ho, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hr l
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxo, map_one]

theorem w383250 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.v294081 K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.w213036 P ↔ S.v089970 τ p ∈ S.w213036 P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.v294081 S.E} (hb : b ∈ S.w885065 P) :
    S.v089970 τ b ∈ S.w885065 P := by
  rw [S.w594019] at hb ⊢
  intro p hp
  have h1 : S.v089970 τ (S.v089970 τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.w963817, mul_inv_cancel, S.v834731, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end w374319

open w374319 in
theorem w444835 : w374319 := by
  intro hCE hSC w886360 w499842 hGE w889387 w784561 w054985 w624850 S K _ _ _ _ P w535621 hgen Γ₀ w603800 w692779 c hc c' hc'
  classical
  obtain ⟨hclosed, -⟩ := hSC S K P hgen
  obtain ⟨S₀, w209012⟩ := hCE S (S.w885065 P) hclosed
  obtain ⟨n₀, hn₀, w079443⟩ := w209012.w385762
  obtain ⟨w896652, -, w310271, -⟩ := w209012
  obtain ⟨F₁, hF₁, w969990, w341120⟩ := w886360 S K P
  obtain ⟨F₂, hF₂, w838196⟩ := w054985 S K P hgen
  haveI := hF₁; haveI := hF₂
  obtain ⟨F, A, Φ, w584841, hF, hA, w282496, hΦ, σ, hσ, hτ⟩ :=
    w784561 S K P w535621 hgen Γ₀ w603800 w692779 (F₁ ⊔ F₂) inferInstance
  have w816915 : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_left.trans w584841)
  have w660804 : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans w584841)
  have w296595 : ∀ h ∈ S.w885065 P, S.v089970 σ h ∈ S.w885065 P := fun h hh =>
    w383250 S P F₁.fixingSubgroup w969990 (w816915 hσ) hh
  have w120671 : Φ ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
    have h1 := congrArg (Polynomial.eval 1) h
    have h2 : (0 : ℤ) = R := by simpa using h1
    exact hR h2.symm
  have hper : ∀ B ⊆ A, S.w486858 P B → ∃ M : ℕ, M ≠ 0 ∧ ∃ B' ⊆ B, S.w486858 P B' ∧
      ∀ t ∈ B', (S.v089970 σ ^ M) t - t ∈ S.w885065 P := by
    intro B hBA hB
    have hrel : ∀ t ∈ B, Polynomial.aeval (S.v089970 σ) (Φ * (Polynomial.X - Polynomial.C 1)) t ∈ S.w885065 P := by
      intro t ht
      have e : Polynomial.aeval (S.v089970 σ) (Polynomial.X - Polynomial.C 1 : Polynomial ℤ) t = S.v089970 σ t - t := by simp
      rw [map_mul, Module.End.mul_apply, e]
      exact ((hτ σ hσ).2 t (hBA ht)).2
    obtain ⟨j, c₀, hj, hB'⟩ := w838196 σ (w660804 hσ) _ (mul_ne_zero w120671 (Polynomial.X_sub_C_ne_zero 1)) B hB hrel
    obtain ⟨t₀, ht₀⟩ := w759367 S hB'
    obtain ⟨N, hN, w988448⟩ := S.w816453 σ t₀
    refine ⟨j * N, mul_ne_zero hj hN, _, fun t ht => ht.1, hB', fun t ht => ?_⟩
    have w163131 : ∀ h ∈ S.w885065 P, (S.v089970 σ ^ j) h ∈ S.w885065 P := fun h hh => w878338 _ w296595 j hh
    have hfix : ((S.v089970 σ ^ j) ^ N) t₀ = t₀ := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact w786900 w988448 j
    rw [pow_mul]
    exact w725874 _ w163131 ht.2 ht₀.2 hfix
  have w537724 : ∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, n • (S.v089970 τ t - t) = 0 := by
    intro t ht
    obtain ⟨n, hn, hnt⟩ := w282496 t ht
    refine ⟨n, hn, fun τ hτ' => ?_⟩
    rw [smul_sub, ← map_nsmul, (hτ τ hτ').1 _ hnt, sub_self]
  let ord : (S.E ≃ₐ[S.k] S.E) → S.G.v294081 S.E → ℕ := fun τ t =>
    addOrderOf (QuotientAddGroup.mk (s := S.w885065 P) (S.v089970 τ t - t))
  have w058731 : ∀ t ∈ A, ∃ n : ℕ, ∀ τ ∈ F.fixingSubgroup, 0 < ord τ t ∧ ord τ t ≤ n := by
    intro t ht
    obtain ⟨n, hn, h⟩ := w537724 t ht
    refine ⟨n, fun τ hτ' => ?_⟩
    have hz : n • (QuotientAddGroup.mk (s := S.w885065 P) (S.v089970 τ t - t)) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, h τ hτ', QuotientAddGroup.mk_zero]
    exact ⟨IsOfFinAddOrder.addOrderOf_pos (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hz⟩),
      addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_ne_zero hn) hz⟩
  have hmax : ∀ t ∈ A, ∃ τ ∈ F.fixingSubgroup, ∀ τ' ∈ F.fixingSubgroup, ord τ' t ≤ ord τ t := by
    intro t ht
    obtain ⟨n, hn⟩ := w058731 t ht
    let V : Set ℕ := {m | ∃ τ ∈ F.fixingSubgroup, ord τ t = m}
    have w713276 : V.Nonempty := ⟨_, 1, one_mem _, rfl⟩
    have hbdd : BddAbove V := ⟨n, by rintro _ ⟨τ, hτ', rfl⟩; exact (hn τ hτ').2⟩
    obtain ⟨τ, hτ', heq⟩ := Nat.sSup_mem w713276 hbdd
    exact ⟨τ, hτ', fun τ' w813094 => heq ▸ le_csSup hbdd ⟨τ', w813094, rfl⟩⟩
  choose! w633036 w291115 w092150 using hmax
  obtain ⟨M₁, hM₁, A₁, w894198, hA₁, w176959⟩ := hper A subset_rfl hA
  let A' : Set (S.G.v294081 S.E) := (fun t => S.v089970 (w633036 t) t) '' A₁
  have w292845 : A' ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact ((hτ _ (w291115 t (w894198 ht))).2 t (w894198 ht)).1
  have hA' : S.w486858 P A' :=
    ⟨w292845.trans hA.1, w341120 A₁ A' hA₁.2 fun p hp => ⟨w633036 p, w816915 (w291115 p (w894198 hp)), p, hp, rfl⟩⟩
  obtain ⟨M₂, hM₂, A₂, w281616, hA₂, w959701⟩ := hper A' w292845 hA'
  let A₃ : Set (S.G.v294081 S.E) := {t ∈ A₁ | S.v089970 (w633036 t) t ∈ A₂}
  have w122372 : S.w486858 P A₃ := by
    refine ⟨fun t ht => hA.1 (w894198 ht.1), w341120 A₂ A₃ hA₂.2 fun p hp => ?_⟩
    obtain ⟨s, hs, rfl⟩ := w281616 hp
    refine ⟨(w633036 s)⁻¹, w816915 (inv_mem (w291115 s (w894198 hs))), ?_⟩
    rw [w752597]
    exact ⟨hs, hp⟩
  obtain ⟨a, b, R, hR, hab⟩ := hΦ (M₁ * M₂) (mul_ne_zero hM₁ hM₂)
  have w286941 : ∀ t ∈ A₃, R • (S.v089970 (w633036 t) t - t) ∈ S.w885065 P := by
    intro t ht
    have htA := w894198 ht.1
    refine w630581 _ w296595 hab ((hτ _ (w291115 t htA)).2 t htA).2 ?_
    have h1 := w198041 _ w296595 (w176959 t ht.1) M₂
    have h2 := w198041 _ w296595 (w959701 _ ht.2) M₁
    rw [mul_comm M₂] at h2
    rw [map_sub]
    convert (S.w885065 P).sub_mem h2 h1 using 1
    abel
  have w618006 : ∀ t ∈ A₃, ∀ τ ∈ F.fixingSubgroup, R.natAbs.factorial • (S.v089970 τ t - t) ∈ S.w885065 P := by
    intro t ht τ hτ'
    have htA := w894198 ht.1
    have hdvd : ord (w633036 t) t ∣ R.natAbs := by
      refine Int.natCast_dvd.1 (addOrderOf_dvd_iff_zsmul_eq_zero.2 ?_)
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
      exact w286941 t ht
    have hle := (w092150 t htA τ hτ').trans (Nat.le_of_dvd (Int.natAbs_pos.2 hR) hdvd)
    obtain ⟨n, hn⟩ := w058731 t htA
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.1 (Nat.dvd_factorial (hn τ hτ').1 hle)
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨w517110, w577065⟩ := w535621
  obtain ⟨g, hg⟩ := w603800
  choose w836701 w730512 using fun γ : S.G.v294081 S.E => (w473788.v294081.w627354 γ).v283658
  let T : Finset S.E := T₃ ∪ w517110.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (w836701 γ)
  have hint : ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → ∀ x : S.G.v294081 S.E,
      (∃ n : ℕ, n ≠ 0 ∧ n • x ∈ Γ₀) → ∀ m : ℕ, S.Integral O (m • x) := by
    intro O w382930 x hx m
    have w723349 : ∀ t ∈ T₃, t ∈ O := fun t ht => w382930 t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
    have hT₄ : ∀ t ∈ w517110, algebraMap S.k S.E t ∈ O := fun t ht =>
      w382930 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
    have w120139 : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (w836701 γ) ∈ O := fun γ hγ l =>
      w382930 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
    obtain ⟨H, -, hH, -, -⟩ := w889387 S O (hT₃ O w723349)
    have w254817 : ∀ γ ∈ (g : Set (S.G.v294081 S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((w257732 S O γ).2 ⟨_, w473788.v294081.w627354 γ, w836701 γ, (w730512 γ).1, (w730512 γ).2, w120139 γ hγ⟩)
    have w651521 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 w254817
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (w257732 S O _).1 ((hH _).1 (w651521 hnx))
    have w314189 : S.Integral O x := (w257732 S O x).2 ⟨_, w473788.v294081.w627354 x,
      w577065 S.E O hT₄ n x _ y hn (w473788.v294081.w627354 x) hy ⟨o, ho, hyo, hyr⟩⟩
    exact (hH _).1 (H.nsmul_mem ((hH x).2 w314189) m)
  have hR' : n₀ * R.natAbs.factorial ≠ 0 := mul_ne_zero hn₀ (Nat.factorial_ne_zero _)
  have w250770 : S.w788159 P P := by
    refine w624850 _ hR' S K P hgen S₀ w896652 w310271 F hF T A₃ w122372 fun x hx => ⟨fun τ hτ' => ?_, fun O hO =>
      hint O hO x (w282496 x (w894198 hx.1)) _⟩
    rw [map_nsmul, ← smul_sub, mul_smul]
    exact w079443 _ (w618006 x hx τ hτ')
  exact w499842 S K K P P hgen w250770 c hc c' hc'

end w387988.w430892
