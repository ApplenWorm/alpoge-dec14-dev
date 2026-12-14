module
public import P.M48646
public import P.M60916

@[expose] public section

namespace w387988.w875162.w044109

open w351061 Matrix WeierstrassCurve

namespace w743343

variable {n : ℕ} [NeZero n]

theorem w426578 (Λ : PeriodPair) (m k : ℤ) : m • Λ.ω₁ + k • Λ.ω₂ ∈ Λ.lattice :=
  Submodule.mem_span_pair.2 ⟨m, k, rfl⟩

theorem w387514 (Λ : PeriodPair) (c : Fin 2 → ℤ) :
    (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - w030968 Λ (fun i => (c i : ZMod n)) ∈ Λ.lattice := by
  have w573381 : ∀ i, (((c i : ZMod n).val : ℕ) : ℂ) = c i - n * ((c i / n : ℤ) : ℂ) := by
    intro i
    have hz : (((c i : ZMod n).val : ℕ) : ℤ) = c i - n * (c i / n) := by
      rw [ZMod.val_intCast, Int.emod_def]
    have := congrArg (Int.cast : ℤ → ℂ) hz
    push_cast at this
    exact this
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - w030968 Λ (fun i => (c i : ZMod n)) =
      (c 0 / n : ℤ) • Λ.ω₁ + (c 1 / n : ℤ) • Λ.ω₂ := by
    simp only [w030968, w573381, zsmul_eq_mul]
    field_simp
    ring
  rw [key]
  exact w426578 Λ _ _

theorem w315000 (Λ : PeriodPair) (a b : Fin 2 → ZMod n) :
    w030968 Λ a + w030968 Λ b - w030968 Λ (a + b) ∈ Λ.lattice := by
  have h := w387514 (n := n) Λ (fun i => ((a i).val : ℤ) + (b i).val)
  have hc : (fun i => ((((a i).val : ℤ) + (b i).val : ℤ) : ZMod n)) = a + b := by
    funext i
    simp
  simp only [hc] at h
  convert h using 2
  simp only [w030968]
  push_cast
  ring

theorem w775524 (Λ : PeriodPair) (a : Fin 2 → ZMod n) :
    n • w030968 Λ a ∈ Λ.lattice := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : n • w030968 Λ a = ((a 0).val : ℤ) • Λ.ω₁ + ((a 1).val : ℤ) • Λ.ω₂ := by
    simp only [w030968, nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    field_simp
  rw [key]
  exact w426578 Λ _ _

theorem w224708 {G : Type*} [AddCommGroup G] (Λ : PeriodPair) (φ : ℂ →+ G)
    (w441061 : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice) (n : ℕ) [NeZero n] :
    ∃ ψ : (Fin 2 → ZMod n) →+ G, ∀ a, ψ a = φ (w030968 Λ a) :=
  ⟨AddMonoidHom.mk' (fun a => φ (w030968 Λ a)) fun a b => by
    have h := (w441061 _).2 (w315000 Λ a b)
    rw [map_sub, map_add, sub_eq_zero] at h
    exact h.symm, fun _ => rfl⟩

noncomputable def v315995 (W : WeierstrassCurve v864631) :
    W.toAffine.Point →+ (W.map (algebraMap v864631 ℂ)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (W' := W) (S := v864631) (Algebra.ofId v864631 ℂ)

theorem w890516 (W : WeierstrassCurve v864631) : Function.Injective (v315995 W) :=
  WeierstrassCurve.Affine.Point.map_injective _

theorem w596645 (w074880 : w244594) {W : WeierstrassCurve v864631} (hΔ : W.Δ ≠ 0)
    {q : ℕ} (hq : q.Prime) (P : (W.map (algebraMap v864631 ℂ)).toAffine.Point) (hP : q • P = 0) :
    P ∈ (v315995 W).range := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨⟨x', rfl⟩, y', rfl⟩ := w074880 W q x y h hΔ hq hP
    exact ⟨.some x' y' ((WeierstrassCurve.Affine.baseChange_nonsingular (W := W) (Algebra.ofId v864631 ℂ).injective x' y').mp h), rfl⟩

theorem v768555 {G : Type*} [AddCommGroup G] {W : WeierstrassCurve v864631}
    (ψ : G →+ (W.map (algebraMap v864631 ℂ)).toAffine.Point) (hψ : ∀ g, ψ g ∈ (v315995 W).range) :
    ∃ e : G →+ W.toAffine.Point, ∀ g, v315995 W (e g) = ψ g := by
  let E := AddMonoidHom.ofInjective (w890516 W)
  refine ⟨E.symm.toAddMonoidHom.comp (ψ.codRestrict _ hψ), fun g => ?_⟩
  have := congrArg Subtype.val (E.apply_symm_apply ⟨ψ g, hψ g⟩)
  simp only [E, AddMonoidHom.ofInjective_apply] at this
  exact this

noncomputable def w378403 {W : WeierstrassCurve v864631} : W.toAffine.Point → v864631
  | .zero => 0
  | .some x _ _ => x + W.b₂ / 12

noncomputable def w751797 {W : WeierstrassCurve v864631} : W.toAffine.Point → v864631
  | .zero => 0
  | .some x y _ => 2 * y + W.a₁ * x + W.a₃


theorem w759473 {W : WeierstrassCurve v864631} {Λ : PeriodPair}
    {φ : ℂ →+ (W.map (algebraMap v864631 ℂ)).toAffine.Point} (w441061 : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (w107972 : ∀ z ∉ Λ.lattice, ∃ h, φ z = .some (Λ.weierstrassP z - (W.map (algebraMap v864631 ℂ)).b₂ / 12)
      ((Λ.derivWeierstrassP z - (W.map (algebraMap v864631 ℂ)).a₁ *
        (Λ.weierstrassP z - (W.map (algebraMap v864631 ℂ)).b₂ / 12) -
          (W.map (algebraMap v864631 ℂ)).a₃) / 2) h)
    {P : W.toAffine.Point} {z : ℂ} (hPz : v315995 W P = φ z) :
    (w378403 P : ℂ) = Λ.weierstrassP z ∧ (w751797 P : ℂ) = Λ.derivWeierstrassP z := by
  by_cases hz : z ∈ Λ.lattice
  · have hP : P = 0 := w890516 W (by rw [hPz, map_zero, (w441061 z).2 hz])
    subst hP
    exact ⟨(Λ.weierstrassP_coe ⟨z, hz⟩).symm, (Λ.derivWeierstrassP_coe ⟨z, hz⟩).symm⟩
  · obtain ⟨h, hφ⟩ := w107972 z hz
    rcases P with _ | ⟨x, y, hxy⟩
    · exact absurd ((w441061 z).1 (hPz.symm.trans (map_zero _))) hz
    · rw [hφ] at hPz
      change WeierstrassCurve.Affine.Point.some (algebraMap v864631 ℂ x) (algebraMap v864631 ℂ y) _ = _
        at hPz
      obtain ⟨hx, hy⟩ := WeierstrassCurve.Affine.Point.some.inj hPz
      rw [map_b₂] at hx hy
      rw [map_a₁, map_a₃] at hy
      change algebraMap v864631 ℂ (x + W.b₂ / 12) = _ ∧
        algebraMap v864631 ℂ (2 * y + W.a₁ * x + W.a₃) = _
      simp only [map_add, map_mul, map_div₀, map_ofNat]
      constructor
      · linear_combination hx
      · linear_combination 2 * hy + algebraMap v864631 ℂ W.a₁ * hx

theorem w950483 {W : WeierstrassCurve v864631} {σ : v864631 ≃ₐ[ℚ] v864631}
    (hW : W.map (σ : v864631 →+* v864631) = W) {P Q : W.toAffine.Point} (hPQ : w493229 σ P Q) :
    σ (w378403 P) = w378403 Q ∧ σ (w751797 P) = w751797 Q := by
  have hb : σ W.b₂ = W.b₂ := by simpa using congrArg WeierstrassCurve.b₂ hW
  have h1 : σ W.a₁ = W.a₁ := by simpa using congrArg WeierstrassCurve.a₁ hW
  have h3 : σ W.a₃ = W.a₃ := by simpa using congrArg WeierstrassCurve.a₃ hW
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨x, y, h, h', rfl, rfl⟩
  · exact ⟨map_zero σ, map_zero σ⟩
  · simp only [w378403, w751797, map_add, map_mul, map_div₀, map_ofNat, hb, h1, h3]
    exact ⟨trivial, trivial⟩

end w743343

open w743343 in
theorem w160535 : w743343 := by
  intro w958605 w074880 hAdd W Λ p _ hΔ hp hL
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨φ, hsurj, w441061, w107972⟩ := w958605 _ Λ hL
  have hrange : ∀ (q : ℕ) [NeZero q], q.Prime → ∀ a : Fin 2 → ZMod q,
      φ (w030968 Λ a) ∈ (v315995 W).range := fun q _ hq a =>
    w596645 w074880 hΔ hq _ (by rw [← map_nsmul, (w441061 _).2 (w775524 Λ a)])
  obtain ⟨ψ, hψ⟩ := w224708 Λ φ w441061 p
  obtain ⟨χ, hχ⟩ := w224708 Λ φ w441061 2
  obtain ⟨e, he⟩ := v768555 ψ fun a => hψ a ▸ hrange p Fact.out a
  obtain ⟨T, hT⟩ := v768555 χ fun h => hχ h ▸ hrange 2 Nat.prime_two h
  have hsum : ∀ h a, v315995 W (T h + e a) = φ (w734033 Λ h a) := by
    intro h a
    rw [map_add, hT, he, hχ, hψ, w734033, map_add]
  refine ⟨e, fun h a => w378403 (T h + e a), fun h a => w751797 (T h + e a), ?_, ?_,
    fun h a => w759473 w441061 w107972 (hsum h a), ?_⟩
  · intro a b hab
    have hab' := congrArg (v315995 W) hab
    rw [he, he, hψ, hψ] at hab'
    exact w774136 p Λ a b ((w441061 _).1 (by rw [map_sub, hab', sub_self]))
  · intro P hP
    obtain ⟨z, hz⟩ := hsurj (v315995 W P)
    have hpz : p • z ∈ Λ.lattice := by
      rw [← w441061, map_nsmul, hz, ← map_nsmul, hP, map_zero]
    obtain ⟨m, k, w062960⟩ := Submodule.mem_span_pair.1 hpz
    have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
    have hzeq : z = (m * Λ.ω₁ + k * Λ.ω₂) / p := by
      rw [zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul] at w062960
      rw [eq_div_iff hn]
      linear_combination -w062960
    have hsub := w387514 (n := p) Λ ![m, k]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
    rw [← hzeq] at hsub
    refine ⟨fun i => ((![m, k] i : ℤ) : ZMod p), w890516 W ?_⟩
    rw [he, hψ, ← hz]
    have h0 := (w441061 _).2 hsub
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  · intro σ g hW hfix hsend h a
    have h2 : 2 • T h = 0 := w890516 W (by
      rw [map_nsmul, hT, hχ, ← map_nsmul, (w441061 _).2 (w775524 Λ h), map_zero])
    have w043477 : w493229 σ (T h) (T h) := by
      rcases w112154 : T h with _ | ⟨u, v, huv⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [w112154] at h2
        obtain ⟨hu, w573381⟩ := hfix u v huv h2
        exact Or.inr ⟨u, v, huv, by rw [hu, w573381]; exact huv, rfl, by simp only [hu, w573381]⟩
    exact w950483 hW (hAdd W σ hW _ _ _ _ w043477 (hsend a))

end w387988.w875162.w044109
