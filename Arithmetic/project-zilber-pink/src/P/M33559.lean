import P.M58416
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w413174
open Matrix w581521.L v011509 IsLocalRing
open w692049 (w555103)
open w380013 (w193074)
variable {n l : ℕ} {H : w555103 n l} {Λ Λ' : v574918 l} {ν μ μ' η : Fin l → ℤ} {w : w189449 l}
theorem w443008 {α : Type} {N : ℕ} (φ : Fin N → α) {f : α → α} (i : Function.Injective f) (m : ∀ a, f (φ a) ∈ Set.range φ) (a) :
    f^[N.factorial] (φ a) = φ a := by
  classical
  have h : Set.MapsTo f (Set.range φ) (Set.range φ) := Set.forall_mem_range.2 m
  exact (h.coe_iterate_restrict ⟨_, a, rfl⟩ _).symm.trans (congrArg Subtype.val
    ((Function.isPeriodicPt_factorial_card_of_mem_periodicPts ((h.restrict_inj.2 i.injOn).mem_periodicPts ⟨_, a, rfl⟩)).trans_dvd
      (Nat.factorial_dvd_factorial ((Fintype.card_range_le φ).trans_eq (Fintype.card_fin N)))))
theorem w888514 (σ : Std H) {ω : w707904 l} (h : ∀ a, ω (H.wt a) = H.wt a) : ω = 1 := LinearMap.pi_ext' fun k => LinearMap.ext_ring (by
  obtain ⟨a, e⟩ := σ.base.1 k
  exact (e ▸ h a : ω (Pi.single k 1) = Pi.single k 1))
theorem w344779 {ω : w707904 l} {e : ℕ} (e0 : 0 < e) (h : ω ^ e = 1) : ∃ χ, (∀ v, ω v ⬝ᵥ χ = v ⬝ᵥ χ) ∧
    ∀ μ, (∀ v, ω v ⬝ᵥ μ = v ⬝ᵥ μ) → ∀ a, H.wt a ⬝ᵥ χ = 0 → H.wt a ⬝ᵥ μ = 0 := by
  obtain ⟨Ω, w976298⟩ : ∃ Ω, Ω = ∑ i ∈ Finset.range e, ω ^ i := ⟨_, rfl⟩
  obtain ⟨χ, a⟩ := gen (fun a : {a // Ω (H.wt a) ≠ 0} => Ω (H.wt a)) fun a => a.2
  have b : ∀ v, v ⬝ᵥ (fun k => Ω (Pi.single k 1) ⬝ᵥ χ) = Ω v ⬝ᵥ χ := fun v => by
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]
  refine ⟨fun k => Ω (Pi.single k 1) ⬝ᵥ χ, fun v => ?_, fun μ c i d => ?_⟩
  · rw [b, b, ← Module.End.mul_apply, w976298, Finset.sum_mul]
    simp only [← pow_succ, w441310 (ω ^ ·) (h.trans (pow_zero ω).symm)]
  have f : ∀ j v, (ω ^ j) v ⬝ᵥ μ = v ⬝ᵥ μ := fun j v => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, c, ih]
  have := congrArg (· ⬝ᵥ μ) (show Ω (H.wt i) = 0 from by_contra fun z => a ⟨i, z⟩ (b _ ▸ d))
  simpa [w976298, LinearMap.sum_apply, sum_dotProduct, f, e0.ne'] using this
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' u u' M : w427199 n R}
theorem w629621 (γ : w161820 H R) (h : g ∈ G H Λ A) : g⁻¹ ∈ G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  let ⟨_, a, e⟩ := w086024 γ h; (inv_eq_right_inv e).symm ▸ ⟨a, e, mul_eq_one_comm.1 e⟩
theorem w823280 {R' : Type} [CommRing R'] {Φ : Type} [FunLike Φ R R'] [RingHomClass Φ R R'] (φ : Φ) (e : g * g' = 1) :
    g.map φ * g'.map φ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero φ) (map_one φ)]
theorem v745273 (e : g * g' = 1) (M : w427199 n R) : g * (g' * M) = M := by rw [← mul_assoc, e, one_mul]
theorem w606573 (τ : R ≃+* R) (e : g * g' = 1) (h : v174850 H w (g' * g.map τ)) (j : ℕ) :
    ∀ a b, H.wt a ≠ (v676901 w ^ j) (H.wt b) → (g' * g.map (τ ^ j : R ≃+* R)) a b = 0 := by
  induction j with
  | zero => exact fun a b f => (w536605 (mul_eq_one_comm.1 e) a b).trans (one_apply_ne fun z => f (by rw [z]; rfl))
  | succ j ih =>
    intro a b f
    rw [show g' * g.map (τ ^ (j + 1) : R ≃+* R) = g' * g.map τ * (g' * g.map (τ ^ j : R ≃+* R)).map τ by
      rw [Matrix.map_mul, mul_assoc, v745273 (w823280 τ e), pow_succ']; rfl, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases k : H.wt c = (v676901 w ^ j) (H.wt b)
    · rw [h a c (by rw [k]; rwa [pow_succ'] at f), zero_mul]
    · rw [map_apply, ih c b k, map_zero, mul_zero]
theorem w238708 (γ : w161820 H R) {a b c : w427199 n R} (h : u ∈ w938593 H Λ ⊤ η) (h' : u' ∈ w938593 H Λ ⊤ η) (p : a ∈ G H (w095070 Λ η) ⊤)
    (q : b ∈ G H (w095070 Λ η) ⊤) (r : c ∈ G H (w095070 Λ η) ⊤) (t : R) (k : t • (a * u * b * u' * c) ∈ w794519 A) : t • (a * b * c) ∈ w794519 A := by
  obtain ⟨a1, a2, a3⟩ := w629621 γ p
  obtain ⟨w747348, w583709, w462446⟩ := w629621 γ (mul_mem p q)
  have s := w433694 (mul_mem (mul_mem p q) r)
  have := w680974 (S'' := {v | v ⬝ᵥ η ≠ 0}) ((w340474 γ).1 (mul_mem (w811723 γ p a1 a2 h) (w811723 γ (mul_mem p q) w747348 w583709 h'))).2 s
    fun v f w f' => by simpa [add_dotProduct, (w844146.1 f').2] using f.2.ne'
  rw [sub_mul, one_mul, mul_assoc (a * u * _), mul_assoc (a * b * u'), v745273 w462446, mul_assoc (a * u), mul_assoc a b u',
    mul_assoc a _ c, v745273 a3, ← mul_assoc, ← mul_assoc] at this
  refine w436783.2 fun i j => (eq_or_ne ((H.wt i - H.wt j) ⬝ᵥ η) 0).elim (fun z => ?_) fun z => ?_
  · rw [Matrix.smul_apply, ← sub_eq_zero.1 (this i j (not_not.2 z))]
    exact w436783.1 k i j
  · rw [Matrix.smul_apply, s i j fun f => z f.2, smul_zero]
    exact zero_mem _
theorem w142278 (h : v174850 H w g) (e : g * g' = 1) (k : M ∈ w681938 H R (w915899 μ')) (d : ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ) : w380013.w925180 H μ (g' * M * g) :=
  fun i j f => Matrix.mul_apply.trans (Finset.sum_eq_zero fun b _ => by
    by_cases p : H.wt b = w (H.wt j)
    · refine mul_eq_zero_of_left (Matrix.mul_apply.trans (Finset.sum_eq_zero fun a _ => ?_)) _
      by_cases q : H.wt i = w.symm (H.wt a)
      · refine mul_eq_zero_of_right _ (k a b fun z => f.not_ge ?_)
        rw [← d, ← d (H.wt i), q, w.apply_symm_apply, ← p, ← sub_nonneg, ← sub_dotProduct]
        exact z
      · rw [h.v308409 e i a q, zero_mul]
    · rw [h b j p, mul_zero])
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring K} {ϖ : Kˣ} {g g' b t : w427199 n K} (γ : w207723 H O.toSubring)
include γ
theorem w694401 (η) (h : g ∈ G H Λ ⊤) : ∃ u ∈ w938593 H Λ ⊤ η, ∃ m ∈ G H (w095070 Λ η) ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * m * k := by
  obtain ⟨ρ, a, b, -⟩ := γ.d.w739279.refine η
  obtain ⟨u, u1, t, t1, k, w456038, rfl⟩ := γ.d.w451289 (fun i c _ => a i c) h
  obtain ⟨u, w780697, m, m1, rfl⟩ := (γ.map O.toSubring.subtype).d.tow161820.w438737 (Λ' := w095070 Λ η) (fun _ => w844146.1)
    (fun _ p q => w844146.2 ⟨p, q⟩) b u1
  exact ⟨u, w780697, _, mul_mem m1 (v011509.w202949 t1), k, w456038, by rw [mul_assoc u]⟩
theorem w741935 (h : g ∈ N H Λ O.toSubring) : ∃ w, v174850 H w g :=
  ((γ.map O.toSubring.subtype).d.w049119 ⟨w515524 le_top h.1, h.2⟩).2.imp fun _ => And.left
variable (φ : w931262 O ϖ)
include φ
theorem v665522 (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hb : w293723.w875043 H Λ O.toSubring ϖ μ b) (h : g ∈ G H Λ ⊤)
    (k : g⁻¹ * b * g ∈ G H (w095070 Λ η) ⊤) : ∃ μ', w613442 H (w095070 Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' ∧ (∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1) ∧
      ∃ s ∈ G H Λ O.toSubring, ∃ w, v174850 H w s ∧ ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ := by
  have δ := (γ.map O.toSubring.subtype).d.tow161820
  obtain ⟨g1, g2, w731638⟩ := w629621 δ h
  obtain ⟨u, u1, m, m1, y, w223984, e⟩ := w694401 γ η g1
  obtain ⟨u', w780697, w991243⟩ := w340419 δ u1
  obtain ⟨w066881, w894543, w258653⟩ := w629621 δ m1
  obtain ⟨y2, w501625, -⟩ := w629621 δ w223984
  obtain ⟨μ', -, w456038, a1, w475049, a2, f⟩ := γ.d.w686410 φ (mul_mem (mul_mem w066881 k) m1)
  have le : ∀ {k}, k ∈ G H (w095070 Λ η) O.toSubring → k ∈ w794519 O.toSubring := w271482 γ
  have t1 : w613442 H (w095070 Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' := by
    have := w613442.w391106 φ δ w066881 w258653 (((w613442.G (w629621 δ a1).1).w061407 (.w857491 μ')).w351944 (.G (w629621 δ a2).1))
    rwa [f, mul_assoc w456038⁻¹, mul_assoc _ w475049, (w629621 δ a2).2.1, mul_one, v745273 (w629621 δ a1).2.2, mul_assoc m⁻¹, v745273 w894543, mul_assoc _ m,
      w894543, mul_one] at this
  obtain ⟨c1, w747348, c2, w583709, rfl⟩ := hb
  have t2 : ∀ i, -1 ≤ H.wt i ⬝ᵥ μ' := fun i => by
    have := w436783.1 (w238708 (A := O.toSubring) δ w780697 u1 (mul_mem (w515524 le_top a1) w066881) k (mul_mem m1 (w515524 le_top a2)) ϖ.1 (by
      convert mul_mem (mul_mem (mul_mem (le a1) (w271482 γ (mul_mem w223984 w747348))) (show ϖ.1 • H.w857491 μ ϖ ∈ _ from w436783.2 fun i j => by
        rw [w555103.w857491, Matrix.smul_apply, diagonal_apply]
        split_ifs
        · rw [smul_eq_mul, ← Units.val_mul, ← _root_.zpow_one_add]
          exact (φ.pow _).2 (by have := abs_le.1 (c i); omega)
        · simp)) (mul_mem (w271482 γ (mul_mem w583709 y2)) (le a2)) using 1
      have e' : ∀ M, g * (u * (m * M)) = y⁻¹ * M := fun M => by
        rw [← v745273 g2 (y⁻¹ * M), e, mul_assoc, mul_assoc, v745273 w501625]
      simp only [mul_assoc, e', mul_smul_comm, smul_mul_assoc]
      simp only [e, mul_assoc, v745273 (mul_eq_one_comm.1 w991243), v745273 w258653])) i i
    rw [mul_assoc w456038, ← mul_assoc _ m, mul_assoc w456038, ← f, w555103.w857491, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
      ← Units.val_mul, ← _root_.zpow_one_add, φ.pow] at this
    omega
  have w823203 : ∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1 := fun i => abs_le.2 ⟨t2 i, by
    obtain ⟨j, e⟩ := w224517 γ.d.w739279 i
    have := t2 j
    rw [w964868 e] at this
    omega⟩
  obtain ⟨ω, w802905, w538570⟩ := w794718 (Λ' := Λ) γ.d.w739279 one_pos (w837185 φ γ (t1.mono fun _ a => a.1)
    (w613442.w391106 φ δ h g2 (((w613442.G w747348).w061407 (.w857491 μ)).w351944 (.G w583709)))) (fun i a => ⟨w823203 i, fun _ => a⟩) (fun i _ => c i) (by simp)
  obtain ⟨s, s1, w, s2, w624511⟩ := w762491 γ.x w802905
  exact ⟨μ', t1, w823203, s, s1, w, s2, fun v => by rw [w624511, w538570]⟩
variable (τ : K →+* K) (i : ∀ a ∈ O.toSubring, τ a ∈ O.toSubring)
include i
theorem w620617 (f : Units.map τ ϖ = ϖ) (h : g ∈ G H Λ ⊤) (k : g⁻¹ * g.map τ ∈ G H (w095070 Λ η) ⊤) :
    w613442 H (w095070 Λ η) O.toSubring ϖ (g⁻¹ * g.map τ) 0 := by
  have δ := (γ.map O.toSubring.subtype).d.tow161820
  obtain ⟨g1, g2, w731638⟩ := w629621 δ h
  obtain ⟨u, u1, m, m1, y, w223984, e⟩ := w694401 γ η g1
  obtain ⟨u', w780697, w991243⟩ := w340419 δ u1
  obtain ⟨w066881, w894543, w258653⟩ := w629621 δ m1
  obtain ⟨y2, w501625, -⟩ := w629621 δ w223984
  have w743280 := w147120 τ δ.two (A' := ⊤) (fun _ _ => trivial) m1
  obtain ⟨q, hq⟩ := w613442.ex φ m1
  have := (hq.w351944 (.G (γ.d.int (mul_mem (mul_mem w066881 k) w743280) (w436783 (A := O.toSubring).1 (by
    have := w238708 (A := O.toSubring) δ w780697 (w600969 τ δ.two u1) w066881 k w743280 1 (by
      convert mul_mem (w271482 γ w223984) (w271482 γ (w147120 τ δ.two i y2)) using 1
      rw [one_smul, ← v745273 g2 y⁻¹, e]
      simp only [mul_assoc, w501625, mul_one, Matrix.map_mul, v745273 (mul_eq_one_comm.1 w991243), v745273 w258653])
    rwa [one_smul] at this))))).mul ((f ▸ hq.map τ δ.two i).v308409 δ (w823280 τ w894543))
  rwa [add_neg_cancel, mul_assoc, mul_assoc, w823280 τ w894543, mul_one, v745273 w894543] at this
theorem v066965 {u : Kˣ} (a : u ∈ O.toSubring.toSubmonoid.units) (f : Units.map τ ϖ = u * ϖ) (e : g * g' = 1) (c : b.map τ = b)
    (h : g' * g.map τ ∈ G H Λ O.toSubring) (m : v174850 H w (g' * g.map τ)) (ht : t ∈ T H O.toSubring)
    (d : g' * b * g = t * H.w857491 η ϖ) (v) : w v ⬝ᵥ η = v ⬝ᵥ η := by
  have δ := (γ.map O.toSubring.subtype).d.tow161820
  obtain ⟨η', d'⟩ := v757872 w η
  obtain ⟨t', t1, t2⟩ := v011509.w296321 ht
  obtain ⟨h1, h2, -⟩ := w629621 δ h
  have k := congrArg (fun M => t' * (g' * g.map τ * M.map τ * H.w857491 (-η) ϖ)) d
  simp only [Matrix.map_mul, c] at k
  rw [show (H.w857491 η ϖ).map τ = _ from w956639 τ η ϖ, f, ← w019502, mul_assoc (g'.map τ), mul_assoc g', v745273 (w823280 τ e), ← v745273 e (g.map τ),
    ← mul_assoc b, ← mul_assoc g', ← mul_assoc g', d, v745273 e, mul_assoc, m.w857491 (μ := -η') fun v => by
      rw [dotProduct_neg, dotProduct_neg, d'], mul_assoc t, v745273 (mul_eq_one_comm.1 t2), ← mul_assoc, w571527] at k
  simp only [mul_assoc, w082909, mul_one] at k
  have := w465138 φ γ.d.w739279 (q := η + -η') fun j => by
    have := v011509.w740360 γ.d.two (mul_mem (mul_mem (v011509.w202949 t1) (mul_mem h (v011509.w202949 (mul_mem (w562119 τ i ht) (w553200 η a.1 a.2))))) h1) j j
    rwa [mul_assoc g', ← k, mul_assoc, h2, mul_one, w555103.w857491, diagonal_apply_eq] at this
  rw [← d' v, add_neg_eq_zero.1 this]
end
end w581521.w476069.w413174
