import P.M42459
import P.M52004
import P.M83603
set_option autoImplicit false

noncomputable section
namespace w249175.P.v658437
open w217432 w239205.T w242173.K w123946 w892023 Matrix Module

section
variable {n n' : Type} [Fintype n] [DecidableEq n]
def w072722 (n : Type) : w811617 n →ₗ[ℚ] V n := (AddMonoidHom.mk' (v382633 : w811617 n → V n) fun a b =>
  Prod.ext (funext fun i => Rat.cast_add (a.1 i) (b.1 i)) (funext fun i => Rat.cast_add (a.2 i) (b.2 i))).toRatLinearMap
theorem w114934 (i k : n) : (((Pi.single i 1 : n → ℚ) k : ℚ) : ℝ) = (Pi.single i 1 : n → ℝ) k := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs
  exacts [Rat.cast_one, Rat.cast_zero]
theorem hb (i : n ⊕ n) : v382633 (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i) = ((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i := by
  rw [Basis.prod_apply, Basis.prod_apply]
  rcases i with i | i
  · simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Pi.basisFun_apply]
    exact Prod.ext (funext (w114934 i)) (funext fun _ => Rat.cast_zero)
  · simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, Pi.basisFun_apply]
    exact Prod.ext (funext fun _ => Rat.cast_zero) (funext (w114934 i))
theorem den {M : Type} [AddCommGroup M] [Module ℝ M] (L L' : V n →ₗ[ℝ] M) (h : ∀ a, L (v382633 a) = L' (v382633 a)) (v : V n) : L v = L' v :=
  LinearMap.congr_fun (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).ext fun i => by rw [← hb, h]) v
theorem w507493 (f : w811617 n →ₗ[ℚ] w811617 n') : ∃ L : V n →ₗ[ℝ] V n', ∀ a, L (v382633 a) = v382633 (f a) := by
  obtain ⟨L, hL⟩ : ∃ L : V n →ₗ[ℝ] V n', ∀ i, L (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i) = v382633 (f (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i)) :=
    ⟨((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).constr ℝ _, Basis.constr_basis _ ℝ _⟩
  exact ⟨L, fun a => LinearMap.congr_fun (f := L.restrictScalars ℚ ∘ₗ w072722 n) (g := w072722 n' ∘ₗ f)
    (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)).ext fun i => (congrArg L (hb i)).trans (hL i)) a⟩
theorem v132842 {Ω : Matrix n n ℂ} (h : w421579 Ω) : ∃ P : V n ≃ₗ[ℝ] (n → ℂ), ∀ a, w443008 Ω a = P a :=
  h.w867373.elim fun P e => ⟨P.toLinearEquiv, fun a => (congrFun e a).symm⟩
theorem w145165 {Ω : Matrix n n ℂ} (h : w421579 Ω) {N N' : Matrix n' n ℂ} (e : ∀ a, N *ᵥ w443008 Ω (v382633 a) = N' *ᵥ w443008 Ω (v382633 a)) (z : n → ℂ) : N *ᵥ z = N' *ᵥ z := by
  obtain ⟨P, hP⟩ := v132842 h
  obtain ⟨v, rfl⟩ := P.surjective z
  simp only [hP] at e
  exact den (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (N'.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) e v
end

variable {g h : ℕ}
theorem v642264 {a : w811617 (Fin g)} : v382633 a ∈ w433119 g ↔ a ∈ w829584 (Fin g) := w407663.w803498.trans w663529.w495393.symm
theorem v228444 {b : V (Fin g)} (m : b ∈ w433119 g) : ∃ a, v382633 a = b := by
  obtain ⟨l, rfl⟩ := w407663.w803498.1 m
  exact ⟨(fun i => l.1 i, fun i => l.2 i), Prod.ext (funext fun i => Rat.cast_intCast _) (funext fun i => Rat.cast_intCast _)⟩
theorem w029106 {r : ℚ} (m : ∀ q : ℚ, q * r ∈ AddSubgroup.zmultiples (1 : ℚ)) : r = 0 := by
  by_contra n
  obtain ⟨k, e⟩ := AddSubgroup.mem_zmultiples_iff.1 (m (2⁻¹ * r⁻¹))
  rw [mul_assoc, inv_mul_cancel₀ n, zsmul_one, mul_one] at e
  have : (2 * k : ℤ) = 1 := by
    have e' : ((2 * k : ℤ) : ℚ) = (1 : ℤ) := by push_cast; rw [e]; norm_num
    exact Int.cast_injective e'
  omega
theorem w415658 {a : w811617 (Fin g)} (m : ∀ q : ℚ, q • a ∈ w829584 (Fin g)) : a = 0 :=
  Prod.ext (funext fun i => w029106 fun q => (m q).1 i trivial) (funext fun i => w029106 fun q => (m q).2 i trivial)

variable {G T : Type} [AddCommGroup G] [AddCommGroup T] {Λ : AddSubgroup (Fin g → ℂ)} (u : AddSubgroup ((Fin g → ℂ) × G))
  (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (ρ : T →+ V (Fin h) ⧸ w433119 h)
def w265173 (N : Matrix (Fin h) (Fin g) ℂ) (f : G → T) : Prop := ∀ z p (b : V (Fin h)), (z, p) ∈ u → w443008 W b = N *ᵥ z → ρ (f p) = b
variable {u Ω W ρ} {e : Q →+* ℂ} {x : T → w529675 (Fin h) 4 → Q} {τ : w811617 (Fin h) →+ T} {π : w811617 (Fin g) →+ G} {ψ : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin h)} {N : Matrix (Fin h) (Fin g) ℂ}

theorem v122109 (B : Base Λ u) {z : Fin g → ℂ} {p p' : G} (a : (z, p) ∈ u) (b : (z, p') ∈ u) : p = p' :=
  sub_eq_zero.1 (B.ker.2 _ (by rw [← sub_self z]; exact u.sub_mem a b))

theorem v537254 (w131841 : w549248) (alg : w655437) (w159225 : w628073) (B : Base Λ u) (s : w421579 Ω) (s' : w421579 W) (w715738 : w703009 e W x τ ρ) (hπ : ∀ a, (w443008 Ω (v382633 a), π a) ∈ u)
    (hΛ : ∀ a, w443008 Ω a ∈ Λ → a ∈ w433119 g) {I : Type} [Fintype I] {y : G → I → Q} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} (t0 : w292459 Λ H ϑ)
    (t1 : ∀ z, ϑ z ≠ 0) (t2 : ∀ z p, (z, p) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y p)) (w823203 : ∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ)
    (w748634 : ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ p, (z, p) ∈ u) (hN : ∀ a, w443008 W (v382633 (ψ a)) = N *ᵥ w443008 Ω (v382633 a)) (hk : ∀ a, π a = 0 → ψ a ∈ w829584 _) :
    ∃ F : G →+ T, w265173 u W ρ N F ∧ w799124 y (x ∘ F) := by
  obtain ⟨P, hP⟩ := v132842 s
  obtain ⟨P', hP'⟩ := v132842 s'
  have w020667 : ∀ z, ∃ b, w443008 W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have lt : ∀ l ∈ Λ, ∃ b ∈ w433119 h, w443008 W b = N *ᵥ l := fun l m => by
    obtain ⟨v, rfl⟩ := P.surjective l
    rw [← hP] at m ⊢
    obtain ⟨a, rfl⟩ := v228444 (hΛ v m)
    exact ⟨_, v642264.2 (hk a (v122109 B (hπ a) ((B.ker.1 _).2 m))), hN a⟩
  obtain ⟨H', w769879, w575353, -, r1⟩ := w131841 g h Λ W N s' lt
  have nz : ∀ z, w769879 z ≠ 0 := fun z => by
    obtain ⟨b, hb⟩ := w020667 (N *ᵥ z)
    obtain ⟨κ, w450000, w456038⟩ := r1 z b hb
    rw [w456038]
    exact smul_ne_zero w450000 (s'.w937067 (by decide) (by decide) b)
  have w161593 : ∀ z b t, w443008 W b = N *ᵥ z → ρ t = b → ∃ c : ℂ, w769879 z = c • (e ∘ x t) := fun z b t hb a => by
    obtain ⟨κ, -, w456038⟩ := r1 z b hb
    obtain ⟨c, hc⟩ := w715738.val t b a
    exact ⟨κ * c, by rw [w456038, hc, smul_smul]⟩
  have al := alg g G e Λ u B I _ H H' ϑ w769879 y t0 w575353 (fun z => ⟨t1 z, nz z⟩) t2 w823203 fun z k w450000 m => by
    obtain ⟨v, rfl⟩ := P.surjective z
    rw [← map_nsmul, ← hP] at m
    obtain ⟨a, ha⟩ := v228444 (hΛ _ m)
    have e1 : v382633 ((k : ℚ)⁻¹ • a) = v := ((w072722 _).map_smul _ a).trans (by
      show (k : ℚ)⁻¹ • v382633 a = v
      rw [ha, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 w450000)])
    rw [← hP, ← e1]
    exact (w161593 _ _ _ (hN _) (w715738.tor _)).imp fun c hc => ⟨_, hc⟩
  have ex : ∀ p, ∃ t, ∀ z (b : V (Fin h)), (z, p) ∈ u → w443008 W b = N *ᵥ z → ρ t = b := fun p => by
    obtain ⟨z₀, m₀⟩ := B.w069986 p
    obtain ⟨b₀, h₀⟩ := w020667 (N *ᵥ z₀)
    obtain ⟨κ, w450000, w456038⟩ := r1 z₀ b₀ h₀
    obtain ⟨c, η, hc⟩ := al z₀ p m₀
    obtain ⟨t, ht⟩ := w715738.all b₀ (κ⁻¹ * c) η (by rw [← smul_smul, ← hc, w456038, inv_smul_smul₀ w450000])
    refine ⟨t, fun z b m hb => ht.trans (QuotientAddGroup.eq.2 ?_)⟩
    obtain ⟨b', m', e'⟩ := lt (z - z₀) ((B.ker.1 _).1 (by rw [← sub_self p]; exact u.sub_mem m m₀))
    rw [mulVec_sub, ← hb, ← h₀, hP', hP', hP', ← map_sub] at e'
    rwa [neg_add_eq_sub, ← P'.injective e']
  choose F hF using ex
  have ad : ∀ p q, F (p + q) = F p + F q := fun p q => w715738.inj (by
    obtain ⟨z, m⟩ := B.w069986 p
    obtain ⟨w, m'⟩ := B.w069986 q
    obtain ⟨b, hb⟩ := w020667 (N *ᵥ z)
    obtain ⟨b', hb'⟩ := w020667 (N *ᵥ w)
    rw [map_add, hF p z b m hb, hF q w b' m' hb', hF (p + q) (z + w) (b + b') (u.add_mem m m') (by rw [mulVec_add, ← hb, ← hb', hP', hP', hP', map_add]),
      QuotientAddGroup.mk_add])
  refine ⟨AddMonoidHom.mk' F ad, fun z p b => hF p z b, w159225 g G e Λ u B I _ H H' ϑ y _ t0 t1 t2 w748634 ⟨w769879, w575353, nz, fun z p m => ?_⟩⟩
  obtain ⟨b, hb⟩ := w020667 (N *ᵥ z)
  exact w161593 z b _ hb (hF p z b m hb)

theorem inj (B : Base Λ u) (s : w421579 Ω) (s' : w421579 W) (hπ : ∀ a, (w443008 Ω (v382633 a), π a) ∈ u) (hΛ : ∀ a, w443008 Ω a ∈ Λ → a ∈ w433119 g)
    (hN : ∀ a, w443008 W (v382633 (ψ a)) = N *ᵥ w443008 Ω (v382633 a)) (hk : ∀ a, ψ a ∈ w829584 _ → π a = 0) {F : G →+ T} (hF : w265173 u W ρ N F) : Function.Injective F := by
  obtain ⟨P, hP⟩ := v132842 s
  obtain ⟨P', hP'⟩ := v132842 s'
  obtain ⟨χ, hχ⟩ := ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a z => w415658 fun q => v642264.1 (hΛ _ ((B.ker.1 _).1 (by
    rw [← hk (q • a) (by rw [map_smul, z, smul_zero]; exact zero_mem _)]
    exact hπ _))))
  obtain ⟨L, hL⟩ := w507493 ψ
  obtain ⟨M, hM⟩ := w507493 χ
  refine (injective_iff_map_eq_zero F).2 fun p z => ?_
  obtain ⟨w, m⟩ := B.w069986 p
  obtain ⟨v, rfl⟩ := P.surjective w
  have e1 : w443008 W (L v) = N *ᵥ P v := (hP' _).trans (den (P'.toLinearMap ∘ₗ L) (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (fun a => by
    show P' (L (v382633 a)) = N *ᵥ P (v382633 a)
    rw [hL, ← hP', hN, hP]) v)
  have e2 : M (L v) = v := den (M ∘ₗ L) LinearMap.id (fun a => by
    show M (L (v382633 a)) = v382633 a
    rw [hL, hM]
    exact congrArg v382633 (LinearMap.congr_fun hχ a)) v
  have w694113 := hF _ p _ m e1
  rw [z, map_zero] at w694113
  have w033666 := (QuotientAddGroup.eq_zero_iff _).1 w694113.symm
  obtain ⟨a, ha⟩ := v228444 w033666
  rw [← ha, hM] at e2
  subst e2
  rw [hL] at w033666
  rw [← hP] at m
  exact (v122109 B m (hπ _)).trans (hk _ (v642264.1 w033666))

theorem v224196 (B : Base Λ u) (s : w421579 Ω) (hπ : ∀ a, (w443008 Ω (v382633 a), π a) ∈ u) (hΛ : ∀ a, w443008 Ω a ∈ Λ → a ∈ w433119 g) {M : Matrix (Fin g) (Fin g) ℂ}
    {a : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g)} (h : ∀ b, (M *ᵥ w443008 Ω (v382633 b), π (a b)) ∈ u) (b : w811617 (Fin g)) : w443008 Ω (v382633 (a b)) = M *ᵥ w443008 Ω (v382633 b) := by
  obtain ⟨P, hP⟩ := v132842 s
  obtain ⟨D, hD⟩ : ∃ D : w811617 (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, P (D b) = M *ᵥ w443008 Ω (v382633 b) - w443008 Ω (v382633 (a b)) :=
    ⟨(P.symm.toLinearMap ∘ₗ M.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ w072722 _ - w072722 _ ∘ₗ a, fun b => by
      show P (P.symm (M *ᵥ P (v382633 b)) - v382633 (a b)) = _
      rw [map_sub, P.apply_symm_apply, hP, hP]⟩
  have m : ∀ b, D b ∈ w433119 g := fun b => hΛ _ ((B.ker.1 _).1 (by rw [hP, hD, ← sub_self (π (a b))]; exact u.sub_mem (h b) (hπ _)))
  obtain ⟨c, hc⟩ := v228444 (m b)
  have c0 : c = 0 := w415658 fun q => v642264.1 (by
    have e1 : v382633 (q • c) = D (q • b) := ((w072722 _).map_smul q c).trans (by rw [map_smul, ← hc]; rfl)
    rw [e1]
    exact m _)
  have d0 : D b = 0 := by rw [← hc, c0]; exact (w072722 _).map_zero
  exact (sub_eq_zero.1 (by rw [← hD, d0, map_zero])).symm

end w249175.P.v658437
