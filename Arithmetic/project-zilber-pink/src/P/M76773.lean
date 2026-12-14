import P.M20963

set_option autoImplicit false
open w399838.w020585 (w856897 w314287 w255117 w654380 w122821 w388578 w443216)
variable {R₀ : ℕ} (B₀ : w399838.w524132 R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w837581
open Matrix w260135
open w810138 (v460876 w613553 w238469)
variable {g l : ℕ} [Fact l.Prime]
theorem w964169 (l1 : w810138.v804937) (w485162 : F.w814132) (w575353 : w443054) (r1 : w590087) (D : w063846) {g : ℕ} (io : Fintype.card (w613553 g) ≤ R₀) :
    w856897 9 R₀ (w399838.w020585.w754551 D g) := ⟨(Fintype.card (w613553 g)).factorial, (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide)), fun y U ρ τ i u M M0 => by
  clear io
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, w314287, o⟩ := w375114 u.re.1.1.2.1 ((w485162 D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (w613553 g)).factorial_pos
  generalize (Fintype.card (w613553 g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (w413139 U ρ i m l), (N : ℚ_[l]) • x ∈ w635444 l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (w413139 U ρ i m l ∪ w702044 (w413139 U ρ i m l)), w846178 s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := w130032 (Algebra.adjoin ℚ_[l] (w413139 U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd w314287.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := w449706.v454453 ⟨e, by rw [z.w648733 m l m0]; exact ⟨_, _, d.w910061⟩, s, fun x h => by
      have := w451333 (w700698 c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', w617143, w020316, w209388⟩ := w022620 (fun l _ => Submonoid.closure (w413139 U ρ i m l ∪ {x ∈ w702044 (w413139 U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) w314287) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact w451333 (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact w451333 (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := w576080 w617143 w020316
  have c := (l1 g).1 τ u.re.2.1
  have p : w682678 y U ρ i (J (Fin g) ℚ) (w810138.w040329 τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [w629516]; exact c.2.2.1, fun x h => (w575353 D g U ρ y τ u.re x h).2⟩, u.un, u.w040329⟩
  obtain ⟨τ', -, u'⟩ := p.w316179 E
  have q : ∀ (l : ℕ) [Fact l.Prime], w413139 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' w413139 U ρ i m l :=
    fun l _ => w043516 (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ w413139 U ρ i m l, v201174 x = -x := fun l _ x h =>
    w106288.1 (w067346 u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := w209388 l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← v201174, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := w587278 _ (E.inj _) h
    exact e _ _ x (w209388 l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (w209388 l _ (Submonoid.subset_closure (.inr ⟨w579591 (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (w693447 ℂ A) (by rw [← E.map]; exact n))⟩
end w581521.w418758.w837581
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix w260135 Polynomial
open w810138 (v460876 w300491 w613553 w040329 w814766 w499241)
variable {D : w063846} {g : ℕ} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w300491 g} {i : v460876 g ℚ}
  {c c₁ c₂ c₃ : w773707 y U ρ i}
theorem w429702 (w155686 : w090680) (D : w063846) {g : ℕ} (io : Fintype.card (w613553 g) ≤ R₀) : w856897 8 R₀ (w399838.w020585.w453314 D g) :=
  ⟨((Fintype.card (w613553 g) + 1) ^ Fintype.card (w613553 g) ^ 2) ^ Fintype.card (w613553 g × w613553 g) + 1, by
    rw [Fintype.card_prod]; exact (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide)), fun y U ρ τ i h z => by
  choose α hα using v905798 w155686 h z
  obtain ⟨_, _, d⟩ := z.dA
  obtain ⟨π, k⟩ := ((w138673 U ρ i).val.toLinearMap ∘ₗ (Subalgebra.center ℚ (w138673 U ρ i)).val.toLinearMap
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))
  have ce : ∀ {x : w138673 U ρ i}, x ∈ Subalgebra.center ℚ (w138673 U ρ i) ↔ ∀ a ∈ w138673 U ρ i, a * x.1 = x.1 * a := by
    simp [Subalgebra.mem_center_iff, Subtype.ext_iff]
  obtain ⟨f, hf⟩ := w687345 (w566025 fun p : w613553 g × w613553 g => w618912 (T := fun x : w138673 U ρ i => x ∈ Subalgebra.center ℚ _ ∧
    aeval x (π (single p.1 p.2 1)).1.1.charpoly = 0) (v852754 (S := (fun x => w342685 ℂ x.1) '' {x | _})
      (p := (π (single p.1 p.2 1)).1.1.charpoly.map (algebraMap ℚ ℂ)) (d := Fintype.card (w613553 g)) (by
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, q, rfl⟩
        exact SemiconjBy.map (ce.1 q.1 _ x.2) (w342685 ℂ)) (by
        rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
        rw [← map_sub, IsNilpotent.map_iff w897329] at n
        exact congrArg _ (sub_eq_zero.1 (d.v253188 (x - y).2 fun a m => (isNilpotent_trace_of_isNilpotent
          (Commute.isNilpotent_mul_right (ce.1 (sub_mem p.1 q.1) a m).symm n)).eq_zero)))
      ((charpoly_monic _).map _).ne_zero (natDegree_map_le.trans (charpoly_natDegree_eq_dim _).le) (by
        rintro _ ⟨x, p, rfl⟩
        exact (aeval_map_algebraMap ℂ _ _).trans ((aeval_algHom_apply ((w342685 ℂ).toRatAlgHom.comp (w138673 U ρ i).val) x _).trans
          (by rw [p.2, map_zero])))) (fun x => w342685 ℂ x.1) (fun x p => ⟨x, p, rfl⟩) fun x y _ _ e => Subtype.ext (w897329 e))
  have mem := fun c (p : w613553 g × w613553 g) => And.intro ((MulEquivClass.apply_mem_center_iff (α c)).2 (π (single p.1 p.2 1)).2)
    ((aeval_algHom_apply (α c) _ _).trans ((congrArg _ (Subtype.ext ((aeval_algHom_apply (w138673 U ρ i).val _ _).symm.trans
      (π (single p.1 p.2 1)).1.1.aeval_self_charpoly))).trans (map_zero _)))
  refine ⟨fun c => f fun p => α c (π (single p.1 p.2 1)), fun c₁ c₂ e => ?_⟩
  have e : (α c₁).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π = (α c₂).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π :=
    Matrix.ext_linearMap ℚ fun a b => LinearMap.ext_ring (congrFun (hf _ _ (mem c₁) (mem c₂) e) (a, b))
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := (w138673 U ρ i).toSubmodule)
    ((w138673 U ρ i).val.toLinearMap ∘ₗ ((α c₁).symm.trans (α c₂)).toLinearMap)
  replace hF : ∀ x : w138673 U ρ i, F x.1 = (α c₂ ((α c₁).symm x)).1 := LinearMap.congr_fun hF
  obtain ⟨_, n1, ⟨n, rfl⟩, w570428⟩ := d.w669737 F (fun a m => hF ⟨a, m⟩ ▸ Subtype.property _) (fun a p b q =>
    (hF (⟨a, p⟩ * ⟨b, q⟩)).trans (by rw [map_mul, map_mul, hF ⟨a, p⟩, hF ⟨b, q⟩]; rfl)) fun r p q => by
      have s := LinearMap.congr_fun k ⟨_, (MulEquivClass.apply_mem_center_iff (α c₁).symm).2 ((ce (x := ⟨r, p⟩)).2 q)⟩
      have := LinearMap.congr_fun e ((α c₁).symm ⟨r, p⟩).1
      simp only [LinearMap.comp_apply, show π ((α c₁).symm ⟨r, p⟩).1 = _ from s] at this
      exact (hF ⟨r, p⟩).trans (congrArg Subtype.val (this.symm.trans ((α c₁).apply_symm_apply _)))
  refine ⟨c₂.γ * n * c₁.γ⁻¹, fun x m => ?_, fun b m => (w998303 _ _ _ _ _).2 (w534500 n1 m)⟩
  rw [← hα c₁ x m, ← hα c₂ x m]
  exact (w998303 _ _ _ _ _).2 ((w570428 _ (Subtype.property _)).symm.trans (by rw [hF, AlgEquiv.symm_apply_apply]))⟩
end w581521.w418758
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix w260135 Polynomial
open w810138 (v460876 w300491 w613553 w040329 w814766 w499241)
variable {D : w063846} {g : ℕ} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w300491 g} {i : v460876 g ℚ}
  {c c₁ c₂ c₃ : w773707 y U ρ i}
theorem w231140 (l1 : w810138.v804937) (w575353 : w443054) (r1 : w590087) (w155686 : w090680) (D : w063846) {g : ℕ} (io : Fintype.card (w613553 g) ≤ R₀) :
    w856897 9 R₀ (w399838.w020585.w739612 D g) := by
  classical
  obtain ⟨a, a₀, h1⟩ := w429702 B₀ w155686 D io
  refine ⟨a * ((2 + 1) ^ Fintype.card (w613553 g) ^ 2 + 1), (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide)), fun y U ρ τ i h => ?_⟩
  have z := (r1 D g).choose_spec y U ρ τ i h
  obtain ⟨f, hf⟩ := h1 y U ρ τ i h z
  obtain ⟨f', hf'⟩ := rep (C := Fin ((2 + 1) ^ Fintype.card (w613553 g) ^ 2 + 1)) (R := fun c₁ c₂ : w773707 y U ρ i => ∀ φ, w109292 c₁ c₂ φ →
      w342685 ℝ φ * w040329 c₁.τ = w040329 c₂.τ * w342685 ℝ φ) w210945 fun o => by
    let T := fun j : v460876 g ℝ => j * j = -1 ∧ w109292 o o (j - w040329 o.τ) ∧
      ∀ b ∈ w413114 U ρ i, w342685 ℝ (o.γ.1 * b * o.γ⁻¹.1) * j = j * w342685 ℝ (o.γ.1 * b * o.γ⁻¹.1)
    have cm : ∀ j j', T j → T j' → j * j' = j' * j := fun j j' p q => by
      simpa [sub_mul, mul_sub] using w109292.v276023 z (w265173.w571457 h) ((w507647 o o ℝ).sub_mem p.2.1 q.2.1 :) q.2.2
    obtain ⟨f, hf⟩ := w687345 (w618912 (T := T) (v852754 (S := w499812 '' {j | T j}) (p := X ^ 2 + 1) (d := 2) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact SemiconjBy.map (cm x y p q) w499812) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
      rw [← map_sub, IsNilpotent.map_iff w768348] at n
      refine congrArg _ (sub_eq_zero.1 (((n.pow_succ 1).smul (4 : ℝ)⁻¹).isUnit_add_one.mul_right_eq_zero.1 ?_))
      rw [add_mul, smul_mul_assoc, show (x - y) ^ (1 + 1) * (x - y) = -(4 : ℝ) • (x - y) by
        simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, p.1, q.1, cm y x q p, mul_assoc x y]
        simp only [← mul_assoc x x, p.1, neg_mul, mul_neg, one_mul, mul_one]
        module, one_mul]
      module) (X_pow_add_C_ne_zero two_pos 1) (natDegree_X_pow_add_C (r := 1)).le (by
      rintro _ ⟨x, p, rfl⟩
      simp only [map_add, map_pow, aeval_X, map_one]
      rw [pow_two, ← map_mul, p.1, map_neg, map_one, neg_add_cancel])) w499812 (fun x p => ⟨x, p, rfl⟩) fun _ _ _ _ e => w768348 e)
    choose! u hu using fun c (p : ∃ φ : (v460876 g ℚ)ˣ, w109292 o c φ.1) => show ∃ u : (v460876 g ℝ)ˣ, w109292 o c u.1 from
      p.elim fun φ p => ⟨Units.map (w342685 (ι := w613553 g) ℝ).toMonoidHom φ, p.w342685 ℝ⟩
    have t : ∀ c, (∃ φ : (v460876 g ℚ)ˣ, w109292 o c φ.1) → T ((u c)⁻¹.1 * w040329 c.τ * (u c).1) := fun c p => by
      have k := fun b m => (SemiconjBy.mul_left (SemiconjBy.mul_left ((hu c p).v308409.2 b m) (c.en b m).1.symm)
        ((hu c p).2 b m)).eq
      refine ⟨?_, ⟨w275352.2 fun x m => ?_, fun b m => SemiconjBy.sub_left (k b m) (o.en b m).1.symm⟩, fun b m => (k b m).symm⟩
      · simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [← mul_assoc (w040329 _), ((l1 g).1 _ c.re.2.1).1, neg_mul, one_mul, mul_neg, Units.inv_mul]
      have k := w275352.1 (hu c p).1
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, (w575353 _ _ _ _ _ _ o.re x m).2, ← (u c).mul_right_inj, mul_sub,
        mul_smul_comm, k _ (L.w922871 c.re.1.1.2.2 x m), ← smul_mul_assoc, ← (w575353 _ _ _ _ _ _ c.re x m).2, ← mul_assoc (u c).1 (w541791 _ _ x),
        k x m]
      simp only [mul_assoc, Units.mul_inv_cancel_left, k x m, sub_mul]
    refine ⟨fun c => f ((u c)⁻¹.1 * w040329 c.τ * (u c).1), fun c₁ c₂ p q e φ s => ?_⟩
    have := w109292.v276023 z (w265173.w571457 h) (((hu _ q).v308409.mul (s.w342685 ℝ)).mul (hu _ p)) (t _ p).2.2
    nth_rw 2 [hf _ _ (t _ p) (t _ q) e] at this
    exact (w998303 (u c₁)⁻¹ (u c₂)⁻¹ _ _ _).1 this
  exact ⟨fun c => finProdFinEquiv (f c, f' c), fun c₁ c₂ e => have := Prod.ext_iff.1 (finProdFinEquiv.injective e)
    ⟨hf _ _ this.1, hf' _ _ this.2 (hf _ _ this.1)⟩⟩
end w581521.w418758
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w345778
open Matrix w260135 Topology
open w810138 (v460876 w300491 w613553)
variable {D : w063846} {g : ℕ} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w300491 g} {i : v460876 g ℚ} {c₁ c₂ c₃ : w773707 y U ρ i}
variable {l m : ℕ} [Fact l.Prime] {n n' χ : v460876 g ℚ_[l]}
variable (u : w265173 y U ρ τ i) (z : w254209 U ρ τ i) (m0 : 0 < m)
include u
include z m0
omit u z m0 in
theorem w406310 (w744206 : w590087) (w420516 : w494866) (w031609 : w435401) (D : w063846) {g : ℕ} (io : Fintype.card (w613553 g) ≤ R₀) : w856897 9 R₀ (w399838.w020585.w104908 D g) :=
  ⟨Fintype.card (Fin (Fintype.card (w613553 g)) → Fin (Fintype.card (w613553 g) + 1)) + Fintype.card (w613553 g), by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide)), fun y U ρ τ i m M G l _ w234606 => by
  have u := G.un
  have z := (w744206 D g).choose_spec y U ρ τ i u
  have e := z.w648733 m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := w130032 (Algebra.adjoin ℚ_[l] (w413139 U ρ i m l))
  have L : w449706 (w413139 U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.w910061⟩, 0, fun o k =>
    w025625.2 ((Submonoid.closure_le (S := (w635444 l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r w130284 c₁ c₂ T φ ⟨χ, a, b, b'⟩ w882505 pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.v500975
    let S : Setoid (w773707 y U ρ i) := ⟨fun c c' => ∃ χ : (v460876 g ℚ_[l])ˣ, w109292 c c' χ.1, fun _ => ⟨1, w313357⟩, fun ⟨_, h⟩ => ⟨_, w842948 h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, w206999 h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (w342685 ℚ_[l]).toMonoidHom φ, w378987 k⟩] at h₁ h
    obtain ⟨a, w845128, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (v558972 u z G.pos (hχ c₂)) (v558972 u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.w757149 l w234606 k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.w757149 l w234606 k₂)) (c₂.int l).1.2⟩
    convert w206999 (w206999 (w842948 h₁) (hχ c₂)) (up ((w062030 (c₁ := c₂) u z G.pos).1 w845128)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have w382937 := (w062030 u z G.pos).2 (w807418 (w206999 (w378987 pr.1) (w842948 a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.v757872 (G.w757149 l w234606) w382937 (fun v mv w136914 => by
    have := w314679 pr (w206999 (w842948 a) (up ((w062030 (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem w136914 (c₁.int l).1.2)) b') (w882505.v509008 _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at w382937 n ⊢
    obtain ⟨P⟩ := (w031609 l).1
    have c : Continuous fun x : v460876 g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := w857388 (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := w581437 (e ▸ w382937) f
    have m₁ := e ▸ w139570 (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.w420516 (G.w757149 l w234606) P j m₁ n₀ fun a k a0 => by
      rw [show (w342685 ℚ_[l] (x.map f)).map P.j = w342685 ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine w420516 r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (w130284 _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := w733837 (I.pm j)
    refine ⟨t, (q t _ w382937.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (w613553 g))
    (Fintype.card (Fin (Fintype.card (w613553 g)) → Fin (Fintype.card (w613553 g) + 1))))
  convert w451333 (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [w556455, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩
end w581521.w418758.w345778
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w167404
open Matrix w581521.L w260135
open w810138 (v460876 w300491 w613553 w040329 w814766 w499241)
variable {D : w063846} {g : ℕ} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w300491 g} {i : v460876 g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}
theorem w900886 (a2 : w810138.F.w410957) (l1 : w810138.v804937) (w924829 : F.w311857) (w485162 : F.w814132) (w575353 : w443054) (r1 : w590087) (D : w063846) {g : ℕ}
    (io : Fintype.card (w613553 g) ≤ R₀) (n₀ : D.n ≤ R₀) (k₀ : (w825663 D.L ℤ).det.natAbs ≤ R₀) : w856897 20 R₀ (w399838.w020585.w681210 D g) := by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨w591178 D.n (Fintype.card (w613553 g × w613553 g)) + Fintype.card (w613553 g) ^ 2 * (Fintype.card (w613553 g)).factorial + 2 +
    (w825663 D.L ℤ).det.natAbs, by
      rw [w591178, v122270, v122270, Fintype.card_prod]; exact (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide)), fun y U ρ τ i m M N h w807418 c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ w447730 l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    w368934 fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @w755921 (w613553 g) _ _ D y U (w447730 l) (fun c => w240050.w769822.w223935 a2) w924829 w485162 h.un.re.1 N w807418 (w368934 fun d => n (d.mul_left _))
    (w399838.w020585.w786746 (u _ (le_add_left le_rfl))) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (w228715 l1 w575353 h nm) (w228715 l1 w575353 h nm)
  obtain ⟨π, q⟩ := hf (v708981 l1 w575353 h nm c₁) (v708981 l1 w575353 h nm c₂)
  obtain ⟨b, b', d, bi⟩ := v761929 (Γ := w447730 l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).w523663 p
  obtain ⟨w, w247127, w187560, w850106, w392929⟩ := w562026 d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨w087246, w105579, w358612⟩ := q T
  obtain ⟨f1, f2, w207706⟩ := v463997 d w187560 w850106 w392929 c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => w207706 _ _ (w105579 x e) (fun a o => w067924 c₁ o e) fun a o => w067924 c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (w358612 ψ k.1)⟩, ?_⟩
  have t : T ∈ (w447730 l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (w447730 l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (w447730 l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (w007793 c₂ (d.m' j).1 (bi j).1) (w087246 t))
      (w007793 c₁ (Subalgebra.mul_mem _ (d.m' j).2 w187560) (Subring.mul_mem _ (bi j).2 w247127))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this
end w581521.w418758.w167404
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix w260135 Polynomial
open w810138 (v460876 w300491 w613553 w040329 w814766 w499241)
variable {D : w063846} {g : ℕ} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w300491 g} {i : v460876 g ℚ}
  {c c₁ c₂ c₃ : w773707 y U ρ i}
theorem w210412 (l1 : w810138.v804937) (w412269 : w818452) (r1 : w590087) (w780697 : w035661) {S : w911996} {D : w063846} {g G : ℕ} (hG : 4 * Fintype.card (w613553 g) = G) (g₀ : G ≤ R₀)
    (w733344 : w314287 R₀ (w399838.w020585.w754551 D g)) (gp : w314287 R₀ (w399838.w020585.w681210 D G)) (is : w314287 R₀ (w399838.w020585.w739612 D G)) (bp : w314287 R₀ (w399838.w020585.w104908 D G))
    (w391106 : w314287 R₀ (w399838.w020585.w435767 S D G)) (w130284 : w314287 R₀ (w399838.w020585.w642421 G)) (fl : w314287 R₀ (w399838.w020585.w339455 G)) : w856897 20 R₀ (w399838.w020585.w283107 S D g) := by
  classical
  obtain ⟨m, m₀, w733344⟩ := w733344
  dsimp only [w399838.w020585.w754551, w399838.w693945.w236842] at w733344
  rw [hG] at w733344
  clear hG
  obtain ⟨a, a₀, gp⟩ := gp
  obtain ⟨b, b₀, is⟩ := is
  obtain ⟨c, c₀, bp⟩ := bp
  obtain ⟨d, d₀, w391106⟩ := w391106
  obtain ⟨e, e₀, w130284⟩ := w130284
  obtain ⟨f, f₀, fl⟩ := fl
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), by rw [hC]; exact (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide)), fun y k U N ρ τ i r hk un cr w807418 => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := w733344 y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) w807418.1
  obtain ⟨ρ, τ, i, h, w056044⟩ := w733344 y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, w456038, w475049, w303567, w391106⟩ := w391106 y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, w087246, w105579⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk w105579
  obtain ⟨T, t1, t2⟩ := w361913 (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : w810138.w467740 G, w810138.v089970 γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (w130284 _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, w345149⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨w507647 c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, w345149, fun T w407476 => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h w807418 c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 w087246) T w407476
          refine ⟨φ, p.1, w774806 fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((w780697 D G).choose_spec y U ρ τ i h.un r (w056044 r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) w407476 p) fun v => ?_, fun ψ v => p.2 _ (w109292.v201174 z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h w807418 c₁ c₂ l v T w407476
          have o : w109292 c₁ c₂ (φ - φ') := (w507647 c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (w897329 ((w614893 ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (w404164 l1 c₁.re.2.1 c₂.re.2.1 (w345149 _ o)) (by
              rw [← w762776, ← map_mul, w012431, mul_sub, trace_sub, p.2 _ (o.v201174 z), p'.2 _ (o.v201174 z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), w556455, Rat.cast_natCast]
          exact w451333 (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', w630743, w367541, w030712, w437510⟩ := fl k₁ τ T w475049 fun σ s => by
    obtain ⟨x, v, w⟩ := w391106 σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, w456038.trans w630743, w367541, w030712.trans ?_, fun x p => ?_,
    fun σ u s w => (w437510 σ s).imp fun v p => ⟨p.1, p.2, w412269 S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (w774806 fun l _ => ?_).ex
    rw [w556455, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact w451333 (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [w684624, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (w356792 ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' w807418.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))
end w581521.w418758
end
end
