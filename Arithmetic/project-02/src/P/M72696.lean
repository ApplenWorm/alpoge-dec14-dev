import P.M08416
import P.M33298
import P.M46725
import P.M70694
import P.M57867
import P.M47393

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w906888 w439130.w906888.w735106.v105787

namespace w739527

theorem w081612 {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (u M m a₀ P r₀ : A)
    (y B Λ s T : Φ → A) (Y C μ R r₁ r₂ : Φ → Ψ → A)
    (h₀ : r₀ = M * ∑ f, y f * Λ f - a₀ * u - ∑ f, B f * Λ f)
    (h₁ : ∀ f, ∀ ψ ∈ use f, r₁ f ψ = (1 + m * u) * Y f ψ - y f * μ f ψ)
    (h₂ : ∀ f, ∀ ψ ∈ use f, r₂ f ψ = B f * μ f ψ - C f ψ * u)
    (hT : ∀ f, T f = ∑ ψ ∈ use f, μ f ψ * R f ψ) (hs : ∀ f, s f = Λ f * P - T f) :
    M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ =
      u * (a₀ * P + ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ - m * M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) +
        (r₀ * P + ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ + ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) +
          ∑ f, (B f - M * y f) * s f) := by
  have e₂ : ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ =
      ∑ f, B f * T f - u * ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₂ f ψ hψ]; ring
  have e₀ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) = M * ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ => by ring
  have e₁ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ =
      (1 + m * u) * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ - ∑ f, y f * T f := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₁ f ψ hψ]; ring
  have e₃ : ∑ f, (B f - M * y f) * s f =
      (∑ f, B f * Λ f) * P - ∑ f, B f * T f - M * ((∑ f, y f * Λ f) * P) + M * ∑ f, y f * T f := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hs f]; ring
  rw [e₀, e₁, e₂, e₃, h₀]
  ring

theorem v378646 {K A Ψ : Type} [Field K] [CommRing A] [Algebra K A] (s : Finset Ψ) (a : Ψ → A)
    (S : Ψ → Submodule K A) (x : A) (hx : x ∈ ⨆ ψ ∈ s, Submodule.span K {a ψ} * S ψ) :
    ∃ R : Ψ → A, (∀ ψ ∈ s, R ψ ∈ S ψ) ∧ ∑ ψ ∈ s, a ψ * R ψ = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    exact ⟨0, by simp, by simp [hx]⟩
  | insert b s hb ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
    obtain ⟨R, hR, rfl⟩ := ih z hz
    refine ⟨Function.update R b c, fun ψ hψ => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hψ with rfl | h
      · simpa using hc
      · rw [Function.update_of_ne (by rintro rfl; exact hb h)]
        exact hR ψ h
    · rw [Finset.sum_insert hb, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun ψ h => by rw [Function.update_of_ne (by rintro rfl; exact hb h)]

theorem w999827 {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem w744804 (hn : 0 < n) {ι : Type} (l : ι) :
    w199037 p (fun _ : ι => n) (w080701.w702044 p) (X l) = X (σ := v973332 (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [w199037, aeval_X]
  simp only [w317477, WittVector.coeff_mk, dif_pos hn]

theorem w001762 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : v973332 (fun _ : ι => n)) (w573381 : v.1.2 = 0) :
    v957260 p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [v957260, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [w269440, nsmul_eq_mul, Nat.cast_pow, w573381, zero_add, Nat.add_sub_cancel]
  field_simp
  ring

theorem w786542 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    w199037 p (fun _ : ι => n) (w080701.w702044 p) (X l) ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) ω (ω l) := by
  classical
  let v : v973332 (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : v129527 (w080701.w702044 p) (fun _ : ι => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [w744804 hn]
  refine (w606670 (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : v129527 (w080701.w702044 p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (w001762 hn ω _ rfl).le

theorem w579604 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : w090445 p n ι}
    (hQ : Q ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) ω γ) : Q ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) ω γ' :=
  (w606670 (p := p)).2 fun a ha => ((w606670 (p := p)).1 hQ a ha).trans h

theorem v843847 {ι Φ Ψ : Type} :
    v973109 p n (ι := ι) (Φ := Φ) (Ψ := Ψ) = w385978 (w080701.w702044 p) n Sum.inl := by
  refine algHom_ext fun v => ?_
  rw [v973109, w695311, w385978]
  simp only [w317477, WittVector.coeff_mk, dif_pos v.2]
  symm
  exact rename_X _ _

theorem w026052 {ι Φ Ψ : Type} (f : MvPolynomial ι ℤ) :
    v973109 p n (Φ := Φ) (Ψ := Ψ) (w899055 p n f) = w899055 p n (rename Sum.inl f) := by
  have h : (v973109 p n (Φ := Φ) (Ψ := Ψ)).toRingHom.comp
        ((w199037 p (fun _ : ι => n) (w080701.w702044 p)).toRingHom.comp (map (Int.castRingHom _))) =
      ((w199037 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p)).toRingHom.comp (map (Int.castRingHom _))).comp
        (rename Sum.inl).toRingHom := by
    refine w999827 fun l => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X]
    rw [v843847]
    exact w130396 p _ _ _ n Sum.inl l
  exact RingHom.congr_fun h f

theorem w874039 {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p))
      (map (Int.castRingHom (v608917 p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem w928662 {ι : Type} (f : MvPolynomial ι ℤ) :
    w899055 p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (w080701.w702044 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (w090445 p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (w090445 p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (w199037 p (fun _ : ι => n) (w080701.w702044 p)).toRingHom.comp (map (Int.castRingHom _)) =
      (iterateFrobenius (w090445 p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (Int.castRingHom _) (w317477 p (fun _ : ι => n) (w080701.w702044 p)))) := by
    refine w999827 fun l => ?_
    simp [w199037, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, iterateFrobenius_def, WittVector.constantCoeff_apply, coe_eval₂Hom] at this
  exact this

theorem w762274 (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    w899055 p n (r j) ∈ w783971 p (w080701.w702044 p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : v973332 (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : v129527 (w080701.w702044 p) (fun _ : κ => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have w795580 : v957260 p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := w001762 hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (w910113 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact w795580.ge
  · refine (w606670 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [w795580]
    exact_mod_cast hk
  · rw [w928662]
    simp only [AlgHom.toLinearMap_apply, map_pow, w695311]
    rfl

end w739527

open w739527 in
theorem w526458 (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
    (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ)
    (mu : Φ → Ψ → ℕ) (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : w090445 p n ι) (hn : 0 < n)
    (hk : k + 3 ≤ k') (ht : 0 ≤ t) (w642605 : ∀ l, τ (.inl l) = w l * t) (w616357 : τ (.inr (.inl 1)) = t)
    (w115762 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t)
    (hP : P ∈ w271546 p _ _ 1 k) (w354342 : ∀ f, w011663 p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) :
    ∃ R : Φ → Ψ → w090445 p n ι,
      w899055 p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, w899055 p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          v973109 p n (R f ψ) ∈
        w793878 p n k' (fun i => map (Int.castRingHom (v608917 p)) (w782342 ρ Λ μ use i)) (fun _ => .inr (.inl 0))
          (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
      (∀ f, w899055 p n (Λ f) * P - ∑ ψ ∈ use f, w899055 p n (μ f ψ) * R f ψ ∈ w712334 p n k ρ) ∧
      ∀ f, ∀ ψ ∈ use f, R f ψ ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k := by
  classical
  have hR : ∀ f, ∃ R : Ψ → w090445 p n ι, (∀ ψ ∈ use f, R ψ ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k ⊓
      w271546 p (fun _ : ι => n) (w080701.w702044 p) (fun l => (w l : ℝ)) (((E + lam f : ℕ) : ℝ) - mu f ψ)) ∧
      w899055 p n (Λ f) * P - ∑ ψ ∈ use f, w899055 p n (μ f ψ) * R ψ ∈ w712334 p n k ρ := by
    intro f
    have h := w354342 f
    unfold w011663 at h
    obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.1 h
    obtain ⟨R, w907243, rfl⟩ := v378646 (use f) _ _ x hx
    exact ⟨R, w907243, by rw [← hxz, add_sub_cancel_left]; exact hz⟩
  choose R w907243 w875168 using hR
  refine ⟨R, ?_, w875168, fun f ψ hψ => (Submodule.mem_inf.1 (w907243 f ψ hψ)).1⟩
  have w578897 : (k : ℝ) + 3 ≤ k' := by exact_mod_cast hk
  have hb1 : ∀ a : Ext ι Φ Ψ, w899055 p n (X a) ∈ w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 1 :=
    fun a => by rw [w899055, map_X]; exact w786542 hn 1 a
  have w532975 : ∀ a : Ext ι Φ Ψ, w899055 p n (X a) ∈ w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) τ (τ a) :=
    fun a => by rw [w899055, map_X]; exact w786542 hn τ a
  have w097556 := (w257237 p (w080701.w702044 p) ι (Ext ι Φ Ψ) n Sum.inl 1 1 1 k zero_le_one (fun l => by simp)).1
  have w815403 : ∀ x ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k,
      v973109 p n (Φ := Φ) (Ψ := Ψ) x ∈ w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 k := fun x hx => by
    have := w097556 (Submodule.mem_map_of_mem hx)
    rw [one_mul] at this
    rw [v843847]
    exact this
  have w937202 : ∀ f, ∀ ψ ∈ use f, v973109 p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 k :=
    fun f ψ hψ => w815403 _ (Submodule.mem_inf.1 (w907243 f ψ hψ)).1
  have w248363 := w815403 P hP
  have w187360 : ∀ f, ∀ ψ ∈ use f, v973109 p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) τ (t * (((E + lam f : ℕ) : ℝ) - mu f ψ)) := fun f ψ hψ => by
    have := (w257237 p (w080701.w702044 p) ι (Ext ι Φ Ψ) n Sum.inl (fun l => (w l : ℝ)) τ t _ ht
      (fun l => by rw [w642605, mul_comm])).1 (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (w907243 f ψ hψ)).2)
    rw [v843847]
    exact this
  have hS : ∑ f, ∑ ψ ∈ use f, w899055 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      v973109 p n (R f ψ) ∈ w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 (1 + k) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => w294710 (hb1 _) (w937202 f ψ hψ)
  have w081952 : _ ∈ w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 (k' : ℝ) := w579604 (by linarith) (w294710 (hb1 (Sum.inr (Sum.inl 1))) hS)
  have w822100 : ∑ f, ∑ ψ ∈ use f, w899055 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      v973109 p n (R f ψ) ∈ w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) τ (G * t) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => w579604 (le_of_eq (by push_cast; ring))
      (w294710 (w579604 (w115762 f ψ) (w532975 _)) (w187360 f ψ hψ))
  have w083570 := w532975 (Sum.inr (Sum.inl 1))
  rw [w616357] at w083570
  have w188092 : _ ∈ w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) τ (((G : ℝ) + 1) * t) :=
    w579604 (le_of_eq (by ring)) (w294710 w083570 w822100)
  have w532567 : w793878 p n k' (fun i => map (Int.castRingHom (v608917 p)) (w782342 ρ Λ μ use i))
      (fun _ => (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ)) (fun _ => 1) τ (fun _ => ((G : ℝ) + 1) * t) 1 =
      null (φ := Unit) p (w080701.w702044 p) n k' (fun i => symbol p n (w782342 ρ Λ μ use i)) τ
        (fun _ => ((G : ℝ) + 1) * t) (fun _ _ => w899055 p n (X (Sum.inr (Sum.inl 0)))) (0 + 1) := by
    simp only [w793878, w874039, w899055, map_X, pow_one]
  rw [w532567, null]
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨w081952, w188092⟩,
    (Submodule.mem_iInf _).2 fun _ => SetLike.le_def.1 (mul_le_mul' le_sup_left le_rfl) ?_⟩)
  have w036682 := w081612 use (w899055 p n (X (Sum.inr (Sum.inl 0)))) (w899055 p n (X (Sum.inr (Sum.inl 1))))
    (w899055 p n (X (Sum.inr (Sum.inl 2)))) (w899055 p n (X (Sum.inr (Sum.inl 3))))
    (v973109 p n (Φ := Φ) (Ψ := Ψ) P) (w899055 p n (w782342 ρ Λ μ use (Sum.inr (Sum.inl ()))))
    (fun f => w899055 p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))))
    (fun f => w899055 p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))))
    (fun f => w899055 p n (rename Sum.inl (Λ f)))
    (fun f => v973109 p n (Φ := Φ) (Ψ := Ψ) (w899055 p n (Λ f) * P - ∑ ψ ∈ use f, w899055 p n (μ f ψ) * R f ψ))
    (fun f => ∑ ψ ∈ use f, w899055 p n (rename Sum.inl (μ f ψ)) * v973109 p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => w899055 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))))
    (fun f ψ => w899055 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))))
    (fun f ψ => w899055 p n (rename Sum.inl (μ f ψ)))
    (fun f ψ => v973109 p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => w899055 p n (w782342 ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, false)))))
    (fun f ψ => w899055 p n (w782342 ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, true)))))
    (by simp [w782342, w899055]) (fun f ψ hψ => by simp [w782342, hψ, w899055])
    (fun f ψ hψ => by simp [w782342, hψ, w899055]) (fun _ => rfl)
    (fun f => by simp only [map_sub, map_mul, map_sum, w026052])
  beta_reduce at w036682
  rw [w036682]
  have hrel : ∀ j, w899055 p n (w782342 ρ Λ μ use j) ∈
      w783971 p (w080701.w702044 p) n k' (fun i => symbol p n (w782342 ρ Λ μ use i)) :=
    fun j => w762274 hn k' (by omega) _ j
  have hN : ∀ {x y : w090445 p n (Ext ι Φ Ψ)}, x ∈ w783971 p (w080701.w702044 p) n k' (fun i => symbol p n (w782342 ρ Λ μ use i)) →
      y ∈ w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 (k' : ℝ) →
      x * y ∈ (Submodule.span (w080701.w702044 p) {w899055 p n (X (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ))} ⊔
        w783971 p (w080701.w702044 p) n k' (fun i => symbol p n (w782342 ρ Λ μ use i))) *
          w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 (k' : ℝ) :=
    fun hx hy => Submodule.mul_mem_mul (Submodule.mem_sup_right hx) hy
  have hW : w899055 p n (X (Sum.inr (Sum.inl 3))) * v973109 p n (Φ := Φ) (Ψ := Ψ) P +
      ∑ f, ∑ ψ ∈ use f, w899055 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))) * v973109 p n (R f ψ) -
      w899055 p n (X (Sum.inr (Sum.inl 2))) * w899055 p n (X (Sum.inr (Sum.inl 1))) *
        ∑ f, ∑ ψ ∈ use f, w899055 p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))) * v973109 p n (R f ψ) ∈
      w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 (k' : ℝ) :=
    sub_mem (add_mem (w579604 (by linarith) (w294710 (hb1 _) w248363))
      (sum_mem fun f _ => sum_mem fun ψ hψ => w579604 (by linarith) (w294710 (hb1 _) (w937202 f ψ hψ))))
      (w579604 (by linarith) (w294710 (w294710 (hb1 _) (hb1 _)) hS))
  have w298649 : ∀ i, (fun i => symbol p n (w782342 ρ Λ μ use i)) (Sum.inl i) =
      WittVector.map (w385978 (w080701.w702044 p) n (Sum.inl : ι → Ext ι Φ Ψ)).toRingHom (symbol p n (ρ i)) := fun i => by
    show symbol p n (rename Sum.inl (ρ i)) = _
    rw [w874039, w874039, map_rename, w297168]
  have w469651 := w738128 w257237 w842953 p (w080701.w702044 p) ι (Ext ι Φ Ψ) κ _ n k k' Sum.inl Sum.inl
    (fun i => symbol p n (ρ i)) (fun i => symbol p n (w782342 ρ Λ μ use i)) (by omega) w298649
  have w387345 : ∀ f, v973109 p n (Φ := Φ) (Ψ := Ψ) (w899055 p n (Λ f) * P - ∑ ψ ∈ use f, w899055 p n (μ f ψ) * R f ψ) ∈
      w783971 p (w080701.w702044 p) n k' (fun i => symbol p n (w782342 ρ Λ μ use i)) *
        w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 ((1 : ℝ) * k) := fun f => by
    rw [v843847]
    have := Submodule.mem_map_of_mem (f := (w385978 (w080701.w702044 p) n (Sum.inl : ι → Ext ι Φ Ψ)).toLinearMap) (w875168 f)
    rw [w712334, Submodule.map_mul] at this
    exact SetLike.le_def.1 (mul_le_mul' w469651 w097556) this
  have w668649 : w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 ((1 : ℝ) * k) *
      w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 2 ≤ w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 (k' : ℝ) :=
    Submodule.mul_le.2 fun a ha b hb => w579604 (by linarith) (w294710 ha hb)
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) hW) ?_
  refine add_mem (add_mem (add_mem (hN (hrel _) (w579604 (by linarith) w248363)) ?_) ?_) (sum_mem fun f _ => ?_)
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (w579604 (by linarith) (w937202 f ψ hψ))
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (w579604 (by linarith) (w294710 (hb1 _) (w937202 f ψ hψ)))
  · rw [show ∀ a b : w090445 p n (Ext ι Φ Ψ), a * b = b * a from fun a b => mul_comm a b]
    have h2 : w899055 p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))) - w899055 p n (X (Sum.inr (Sum.inl 1))) *
        w899055 p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))) ∈
        w271546 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) 1 2 :=
      sub_mem (w579604 (by norm_num) (hb1 _)) (w579604 (by norm_num) (w294710 (hb1 _) (hb1 _)))
    have h3 := Submodule.mul_mem_mul (w387345 f) h2
    rw [mul_assoc] at h3
    exact SetLike.le_def.1 (mul_le_mul' le_sup_right le_rfl) (SetLike.le_def.1 (mul_le_mul' le_rfl w668649) h3)

theorem w592213 : w739527 := by
  intro p _ n k k' G E ι κ Φ Ψ _ w ρ Λ lam μ mu use τ t P hn hk ht w642605 w616357 w115762 hP w354342
  obtain ⟨R, h₁, h₂, -⟩ := w526458 p n k k' G E ι κ Φ Ψ w ρ Λ lam μ mu use τ t P hn hk ht w642605 w616357 w115762 hP w354342
  exact ⟨R, h₁, h₂⟩

end w439130.Flat
