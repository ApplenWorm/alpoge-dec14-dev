import P.M52151
import P.M46185
import P.M96542
import P.M50096

namespace w595962.v274497

open w242173.K w123946 Matrix w807688 NumberField Height Module w544855 v240081 w439130.w611278.v274497
open scoped Polynomial AlgebraicGeometry

namespace w173399

section Kernel
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : w544855 g k Γ)

def kernel (n : ℕ) : Subgroup Γ where
  carrier := {σ | ∀ y, n • y = 0 → X.action σ y = y}
  one_mem' y _ := by rw [map_one]; rfl
  mul_mem' {a b} ha hb y hy := by
    calc X.action (a * b) y = X.action a (X.action b y) := by rw [map_mul]; rfl
      _ = y := by rw [hb y hy, ha y hy]
  inv_mem' {a} ha y hy := by
    calc X.action a⁻¹ y = X.action a⁻¹ (X.action a y) := by rw [ha y hy]
      _ = X.action (a⁻¹ * a) y := by rw [map_mul]; rfl
      _ = y := by rw [inv_mul_cancel, map_one]; rfl

end Kernel

variable {K : w870640} {e : w340002 →+* ℂ}

def v144756 (e : w340002 →+* ℂ) (H : Subgroup (w807688.v050344 (e '' K))) : w870640 where
  carrier := {x | ∀ σ ∈ H, σ.1 (e x) = e x}
  mul_mem' {a b} ha hb σ hσ := by rw [map_mul, map_mul, ha σ hσ, hb σ hσ]
  one_mem' σ _ := by rw [map_one, map_one]
  add_mem' {a b} ha hb σ hσ := by rw [map_add, map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := by rw [map_zero, map_zero]
  algebraMap_mem' q σ _ := by rw [eq_ratCast (algebraMap ℚ w340002) q, map_ratCast, map_ratCast]
  inv_mem' a ha σ hσ := by rw [map_inv₀, map_inv₀, ha σ hσ]

theorem w775505 {S : Set w340002} {σ : RingAut ℂ} : σ ∈ w807688.v050344 (e '' S) ↔ ∀ x ∈ S, σ (e x) = e x :=
  Set.forall_mem_image

theorem w928693 {H : Subgroup (w807688.v050344 (e '' K))} {N : w870640} (hKN : K ≤ N)
    (hN : ∀ σ : w807688.v050344 (e '' K), (∀ x ∈ N, σ.1 (e x) = e x) → σ ∈ H) {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) :
    ∃ x ∈ N, e x = z := by
  obtain ⟨n, hn⟩ := w985020 1 (N.toSubfield.map e) (x := z) fun σ hσ => by
    have hσ' : ∀ x ∈ N, σ (e x) = e x := fun x hx => hσ _ (Subfield.mem_map.2 ⟨x, hx, rfl⟩)
    exact hz ⟨σ, w775505.2 fun x hx => hσ' x (hKN hx)⟩ (hN _ hσ')
  rw [one_pow, pow_one] at hn
  obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hn
  exact ⟨x, hx, rfl⟩

theorem w520211 (N : w870640) [Normal ℚ N] (σ : RingAut ℂ) : ∃ s : N ≃ₐ[ℚ] N, ∀ x : N, σ (e x) = e (s x) := by
  let : Algebra N ℂ := (e.comp (algebraMap N w340002)).toAlgebra
  have : IsScalarTower ℚ N ℂ := IsScalarTower.of_algebraMap_eq fun q => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, eq_ratCast (algebraMap ℚ ℂ), eq_ratCast (algebraMap ℚ N),
      map_ratCast, map_ratCast]
  let ϕ : w340002 →ₐ[ℚ] ℂ := ((σ : ℂ →+* ℂ).comp e).toRatAlgHom
  exact ⟨ϕ.restrictNormal' N, fun x => (ϕ.restrictNormal_commutes N x).symm⟩

theorem w670622 {H : Subgroup (w807688.v050344 (e '' K))} {N : w870640} [Normal ℚ N] [FiniteDimensional ℚ N]
    (hN : ∀ τ : w807688.v050344 (e '' K), (∀ x ∈ N, τ.1 (e x) = e x) → τ ∈ H) {σ : w807688.v050344 (e '' K)}
    (hσ : ∀ x ∈ v144756 e H, σ.1 (e x) = e x) : σ ∈ H := by
  let w448691 : Subgroup (N ≃ₐ[ℚ] N) :=
    { carrier := {s | ∃ τ ∈ H, ∀ x : N, τ.1 (e x) = e (s x)}
      one_mem' := ⟨1, H.one_mem, fun _ => rfl⟩
      mul_mem' := by
        rintro s₁ s₂ ⟨τ₁, h₁, e₁⟩ ⟨τ₂, h₂, e₂⟩
        exact ⟨τ₁ * τ₂, H.mul_mem h₁ h₂, fun x => by
          change τ₁.1 (τ₂.1 (e x)) = e (s₁ (s₂ x))
          rw [e₂, e₁]⟩
      inv_mem' := by
        rintro s ⟨τ, h, w353366⟩
        refine ⟨τ⁻¹, H.inv_mem h, fun x => ?_⟩
        change τ.1.symm (e x) = e (s.symm x)
        rw [RingEquiv.symm_apply_eq, w353366, AlgEquiv.apply_symm_apply] }
  obtain ⟨s, hs⟩ := w520211 (e := e) N σ.1
  have w609929 (x : N) (hx : x ∈ IntermediateField.fixedField w448691) : (x : w340002) ∈ v144756 e H := fun τ hτ => by
    obtain ⟨t, ht⟩ := w520211 (e := e) N τ.1
    rw [ht, (IntermediateField.mem_fixedField_iff _ _).1 hx t ⟨τ, hτ, ht⟩]
  have w718680 : s ∈ w448691 := by
    rw [← IntermediateField.fixingSubgroup_fixedField w448691, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    apply e.injective
    rw [← hs]
    exact hσ _ (w609929 x hx)
  obtain ⟨τ, hτ, w353366⟩ := w718680
  have hρ : τ⁻¹ * σ ∈ H := hN _ fun x hx => by
    change τ.1.symm (σ.1 (e x)) = e x
    rw [RingEquiv.symm_apply_eq]
    exact (hs ⟨x, hx⟩).trans (w353366 ⟨x, hx⟩).symm
  simpa using H.mul_mem hτ hρ

theorem v259755 [NumberField K] {H : Subgroup (w807688.v050344 (e '' K))} (H₀ : H.index ≠ 0) (hKL : K ≤ v144756 e H)
    [FiniteDimensional ℚ (v144756 e H)] : finrank ℚ (v144756 e H) ≤ finrank ℚ K * H.index := by
  have : Finite (w807688.v050344 (e '' K) ⧸ H) := Nat.finite_of_card_ne_zero H₀
  have : Countable (v144756 e H) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  choose w653596 w519287 using fun φ : v144756 e H →ₐ[ℚ] ℂ => w240783 (e.comp (algebraMap (v144756 e H) w340002)) (φ : _ →+* ℂ)
  choose w273112 w807033 using fun ψ : K →ₐ[ℚ] ℂ => w240783 (e.comp (algebraMap K w340002)) (ψ : K →+* ℂ)
  let γ (φ : v144756 e H →ₐ[ℚ] ℂ) : w807688.v050344 (e '' K) :=
    ⟨(w273112 (φ.comp (IntermediateField.inclusion hKL)))⁻¹ * w653596 φ, w775505.2 fun x hx => by
      change (w273112 (φ.comp (IntermediateField.inclusion hKL))).symm (w653596 φ (e x)) = e x
      rw [RingEquiv.symm_apply_eq]
      exact (w519287 φ ⟨x, hKL hx⟩).trans (w807033 (φ.comp (IntermediateField.inclusion hKL)) ⟨x, hx⟩).symm⟩
  have inj : Function.Injective fun φ : v144756 e H →ₐ[ℚ] ℂ =>
      (φ.comp (IntermediateField.inclusion hKL), (γ φ : w807688.v050344 (e '' K) ⧸ H)) := by
    intro φ φ' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [QuotientGroup.eq] at h₂
    have e₁ : ((γ φ)⁻¹ * γ φ').1 = (w653596 φ)⁻¹ * w653596 φ' := by
      simp only [γ, Subgroup.coe_mul, Subgroup.coe_inv, h₁]
      group
    ext x
    have hx := x.2 _ h₂
    rw [e₁] at hx
    change (w653596 φ).symm (w653596 φ' (e x)) = e x at hx
    rw [RingEquiv.symm_apply_eq] at hx
    exact (w519287 φ x).symm.trans (hx.symm.trans (w519287 φ' x))
  have c := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := K →ₐ[ℚ] ℂ), AlgHom.card,
    AlgHom.card] at c


section Theta
variable {g M : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g 1 Γ}

theorem w043236 (g₀ : g ≠ 0) (M₀ : M ≠ 0) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    σ.1 (ex (1 / M ^ 2)) = ex (1 / M ^ 2) := by
  have M₁ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  let i : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  let u : Fin g → ℚ := (M : ℚ)⁻¹ • Pi.single i 1
  have w502884 (m : ℕ) (c : w811617 (Fin g)) (h : m • c ∈ w829584 (Fin g)) : m • c ∈ X.lattice := by
    simpa using X.exponent _ h
  have int (m : ℕ) (j : Fin g) : ∃ z : ℤ, m * (M : ℚ) * u j = z := by
    by_cases h : j = i
    · exact ⟨m, by simp [u, h, M₁]⟩
    · exact ⟨0, by simp [u, h]⟩
  have ha : M • ((u, 0) : w811617 (Fin g)) ∈ X.lattice := w502884 _ _ (w938414.v509008.2
    ⟨fun j => (int 1 j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩)
  have hb : M • ((0, u) : w811617 (Fin g)) ∈ X.lattice := w502884 _ _ (w938414.v509008.2
    ⟨fun _ => ⟨0, by simp⟩, fun j => (int 1 j).imp fun z hz => by simpa using hz⟩)
  have mv (c : w811617 (Fin g)) (hc : M ^ 3 • c ∈ w829584 (Fin g)) : w492574 (X.action σ) (2 * M) c c := by
    refine hσ _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    convert w502884 _ _ hc using 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    push_cast
    field_simp
  have hu (j : Fin g) : ∃ z : ℤ, ((M ^ 3 : ℕ) : ℚ) * u j = z := (int (M ^ 2) j).imp fun z hz => by
    rw [← hz]; push_cast; ring
  have p := w594212 (X := X) (σ := σ) M₀ ha hb
    (mv _ (w938414.v509008.2 ⟨fun j => (hu j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩))
    (mv _ (w938414.v509008.2 ⟨fun _ => ⟨0, by simp⟩, fun j => (hu j).imp fun z hz => by simpa using hz⟩))
  have s : ((w419095 ((u, 0) : w811617 (Fin g)) (0, u) : ℚ) : ℂ) = 1 / M ^ 2 := by
    simp [w419095, u, i]
    ring
  rwa [s] at p

theorem w758767 (M₀ : M ≠ 0) (hM : Even M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    ∃ μ : ℂ, ∀ b, σ.1 (w071700 M X.Ω b) = μ * w071700 M X.Ω b := by
  obtain ⟨d, -, hd⟩ := w376132 (X := X) (σ := σ) M₀ hM fun y hy => hσ y (by
    rwa [show 2 * (M ^ 2 * 1 ^ 2) ^ 2 = 2 * M ^ 4 by ring] at hy)
  refine ⟨d, fun b => ?_⟩
  obtain ⟨n, -, hn⟩ := hd _ (w956239.w187149 M₀ b) 0
  have h := hn 0 (by simp [w492574])
  have e₀ : v412643 X.Ω M (w837989 b) (v382633 0) = w071700 M X.Ω b := by
    rw [← w956239.w285369 (X := X)]
    simp [w871485, v382633, w791820 X.w499241, v159054, w071700, ← Pi.zero_def, Prod.mk_zero_zero, w313575, w561525.w287139]
  rw [← e₀]
  simpa using h

theorem w277505 (hM : 4 ∣ M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) : X.w746031 σ (w871485 4 X.Ω) := by
  obtain ⟨m, rfl⟩ := hM
  obtain ⟨d, d₀, hd⟩ := w376132 (X := X) (σ := σ) (r := 4) (by norm_num) ⟨2, rfl⟩
    fun y hy => hσ y (by rw [show 2 * (4 * m) ^ 4 = m ^ 4 * (2 * (4 ^ 2 * 1 ^ 2) ^ 2) by ring, mul_smul, hy, smul_zero])
  exact ⟨d, d₀, fun b => by rw [w956239.w285369 (X := X)]; exact hd _ (w956239.w187149 (by norm_num) b)⟩

end Theta

end w173399

open w173399 in
theorem w967019 : w956198 := by
  intro K _ e G M W G₀ M₀ hM hW
  set H := kernel W (2 * M ^ 4)
  obtain ⟨H₁, w518913, w676378, w754478⟩ := w956239.w701961 W (n := 2 * M ^ 4) (by positivity)
  have le₁ : H₁ ≤ H := fun σ hσ => w754478 σ hσ
  have H₀ : H.index ≠ 0 := ne_zero_of_dvd_ne_zero w518913 (Subgroup.index_dvd_of_le le₁)
  have bound : H.index ≤ w933826 G 1 M := by
    refine (Nat.le_of_dvd (Nat.pos_of_ne_zero w518913) (Subgroup.index_dvd_of_le le₁)).trans (w676378.trans_eq ?_)
    unfold w933826
    congr 3
    ring
  obtain ⟨Z, w512847⟩ := hW (2 * M ^ 4) (by positivity)
  let F : w870640 := K ⊔ IntermediateField.adjoin ℚ (Z : Set w340002)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Z : Set w340002)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  let N : w870640 := IntermediateField.normalClosure ℚ F w340002
  have w619051 : F ≤ N := IntermediateField.le_normalClosure F
  have w983227 : K ≤ N := le_sup_left.trans w619051
  have hN (σ : w807688.v050344 (e '' K)) (hσ : ∀ x ∈ N, σ.1 (e x) = e x) : σ ∈ H :=
    w512847 σ fun z hz => hσ z (w619051 (le_sup_right (a := K) (IntermediateField.subset_adjoin ℚ _ hz)))
  set L := v144756 e H
  have w205866 : K ≤ L := fun x hx σ _ => w775505.1 σ.2 x hx
  have w386976 : L ≤ N := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := w928693 w983227 hN (z := e x) hx
    exact e.injective hyx ▸ hy
  have : FiniteDimensional ℚ L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion w386976).toLinearMap (IntermediateField.inclusion w386976).injective
  have : NumberField L := {}
  have w495285 {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) : z ∈ (e.comp (algebraMap L w340002)).range := by
    obtain ⟨x, -, rfl⟩ := w928693 w983227 hN hz
    exact ⟨⟨x, hz⟩, rfl⟩
  obtain ⟨ζ, hζ⟩ := w495285 fun σ hσ => w043236 G₀ M₀ hσ
  have hM₂ : Even M := even_iff_two_dvd.2 ((by norm_num : (2 : ℕ) ∣ 4).trans hM)
  obtain ⟨y, hy⟩ := v687229.w498979 (H.map (w807688.v050344 (e '' K)).subtype) (e.comp (algebraMap L w340002))
    (fun z hz => w495285 fun σ hσ => hz _ (Subgroup.mem_map_of_mem _ hσ)) (w071700 M W.Ω) fun σ hσ => by
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hσ
      exact w758767 M₀ hM₂ hτ
  refine ⟨L, ‹_›, ⟨W.Ω, e.comp (algebraMap L w340002), y, W.w499241, ⟨ζ, hζ⟩, hy⟩, w205866,
    (v259755 H₀ w205866).trans (Nat.mul_le_mul_left _ bound), rfl, rfl, fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · exact w277505 hM (w670622 hN (w775505.1 hσ))
  · exact w775505.2 fun x hx => hx σ hσ


end w595962.v274497
