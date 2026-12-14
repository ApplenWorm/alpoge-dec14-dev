import Mathlib
set_option autoImplicit false
noncomputable section
namespace w803620.w254386
open Module Submodule Set Pointwise

theorem up {F K M Γ : Type} [Field F] [AddCommGroup K] [Module F K] [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    [LinearOrder Γ] [WellFoundedLT Γ] (cf : Γ → M →+ K) (V : Submodule F K) [FiniteDimensional F V] (hV : ∀ γ m, cf γ m ∈ V)
    (hl : ∀ γ (f : F) m, (∀ γ' < γ, cf γ' m = 0) → cf γ (f • m) = f • cf γ m) (inj : ∀ m, (∀ γ, cf γ m = 0) → m = 0) (G : Finset Γ) :
    ∀ W : Submodule F M, (∀ m ∈ W, ∀ γ, cf γ m ≠ 0 → (∀ γ', cf γ' m ≠ 0 → γ ≤ γ') → γ ∈ G) → finrank F W ≤ G.card * finrank F V := by
  have w544947 : ∀ m γ', cf γ' m ≠ 0 → ∃ γ, cf γ m ≠ 0 ∧ ∀ γ', cf γ' m ≠ 0 → γ ≤ γ' := fun m γ' h => by
    obtain ⟨a, ha, hb⟩ := wellFounded_lt.has_min {γ | cf γ m ≠ 0} ⟨γ', h⟩
    exact ⟨a, ha, fun b h' => not_lt.1 (hb b h')⟩
  refine Finset.induction_on_min G (fun W h => ?_) fun γ G hγ ih W h => ?_
  · have : W = ⊥ := (Submodule.eq_bot_iff W).2 fun m hm => inj m fun γ => by
      by_contra e
      obtain ⟨γ, h1, h2⟩ := w544947 m γ e
      exact Finset.notMem_empty _ (h m hm γ h1 h2)
    rw [this, finrank_bot]
    exact Nat.zero_le _
  · have z : ∀ m ∈ W, ∀ γ' < γ, cf γ' m = 0 := fun m hm γ' l => by
      by_contra e
      obtain ⟨δ, h1, h2⟩ := w544947 m γ' e
      have := h2 γ' e
      rcases Finset.mem_insert.1 (h m hm δ h1 h2) with p | p
      · exact absurd l (not_lt.2 (p ▸ this))
      · exact absurd ((hγ δ p).trans_le this) (not_lt.2 l.le)
    let φ : W →ₗ[F] V :=
      { toFun := fun m => ⟨cf γ m, hV _ _⟩
        map_add' := fun a b => Subtype.ext (map_add (cf γ) a.1 b.1)
        map_smul' := fun f a => Subtype.ext (hl γ f a (z a a.2)) }
    have h1 := ih ((LinearMap.ker φ).map W.subtype) (by
      rintro _ ⟨m, hm, rfl⟩ δ h1 h2
      rcases Finset.mem_insert.1 (h m m.2 δ h1 h2) with p | p
      · have h3 : cf γ m = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hm)
        exact absurd (p ▸ h3) h1
      · exact p)
    rw [Submodule.finrank_map_subtype_eq] at h1
    rw [← φ.finrank_range_add_finrank_ker, Finset.card_insert_of_notMem fun p => lt_irrefl _ (hγ γ p), add_mul, one_mul, add_comm]
    exact add_le_add h1 (Submodule.finrank_le _)

theorem w252397 {R : Type} [Monoid R] {S : Set R} (h : S.Finite) (n : ℕ) : (S ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact finite_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

section
variable (K : Type) {R : Type} [Field K] [CommRing R] [Algebra K R]
def v658437 {n : ℕ} (g : Fin n → R) : Prop := ∀ b : Fin n → R, (∀ i, b i = 0 ∨ IsUnit (b i)) → ∑ i, b i * g i = 0 → ∀ i, b i = 0
def P (E : Set R) (J I : Ideal R) : Prop := ∃ (n : ℕ) (g : Fin n → R), (∀ i, g i ∈ E ∧ g i ∈ I) ∧ v658437 g ∧
  ∀ f ∈ I, f ∈ J.restrictScalars K ⊔ span K (range g)
variable {K} {E : Set R} {J I m : Ideal R} (hm : ∀ r : R, ∃ c : K, r - algebraMap K R c ∈ m)
include hm
theorem v791119 (h : P K E J I) {g : R} (hg : g ∈ E) (hI : ∀ r ∈ m, r * g ∈ I) : P K E J (I ⊔ Ideal.span {g}) := by
  by_cases e : g ∈ I
  · rwa [sup_eq_left.2 ((Ideal.span_singleton_le_iff_mem I).2 e)]
  obtain ⟨n, f, h1, h2, h3⟩ := h
  refine ⟨n + 1, Fin.cons g f, fun i => ?_, fun b hb hs => ?_, fun x hx => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨hg, Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)⟩
    · exact ⟨(h1 i).1, Ideal.mem_sup_left (h1 i).2⟩
  · rw [Fin.sum_univ_succ] at hs
    simp only [Fin.cons_zero, Fin.cons_succ] at hs
    have w277002 : b 0 = 0 := (hb 0).resolve_right fun u => e (by
      have : b 0 * g ∈ I := by
        rw [eq_neg_of_add_eq_zero_left hs]
        exact I.neg_mem (I.sum_mem fun i _ => I.mul_mem_left _ (h1 i).2)
      exact (I.unit_mul_mem_iff_mem u).1 this)
    rw [w277002, zero_mul, zero_add] at hs
    exact Fin.cases w277002 (h2 (fun i => b i.succ) (fun i => hb _) hs)
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    obtain ⟨c, hc⟩ := hm r
    have le : J.restrictScalars K ⊔ span K (range f) ≤ J.restrictScalars K ⊔ span K (range (Fin.cons g f : Fin (n + 1) → R)) :=
      sup_le_sup_left (span_mono (by
        rintro _ ⟨i, rfl⟩
        exact ⟨i.succ, rfl⟩)) _
    have e2 : y + r * g = (y + (r - algebraMap K R c) * g) + c • g := by
      rw [Algebra.smul_def]
      ring
    rw [e2]
    exact add_mem (le (h3 _ (I.add_mem hy (hI _ hc)))) (mem_sup_right (smul_mem _ _ (subset_span ⟨0, rfl⟩)))
theorem w260479 (h : P K E J I) {T : Set R} (hT : T.Finite) : T ⊆ E → (∀ g ∈ T, ∀ r ∈ m, r * g ∈ I) → P K E J (I ⊔ Ideal.span T) := by
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    intro _ _
    rwa [Ideal.span_empty, sup_bot_eq]
  | @insert g T _ _ ih =>
    intro h1 h2
    rw [Ideal.span_insert, sup_comm (Ideal.span {g}), ← sup_assoc]
    exact v791119 hm (ih ((subset_insert _ _).trans h1) fun x hx => h2 x (mem_insert_of_mem _ hx)) (h1 (mem_insert _ _))
      fun r hr => Ideal.mem_sup_left (h2 g (mem_insert _ _) r hr)
theorem v113546 {S Y : Set R} (hS : S.Finite) (hY : Y.Finite) (e : m = Ideal.span Y) {B j : ℕ} (hB : m ^ B ≤ Ideal.span S)
    (hE : ∀ i < j, ∀ d < B, S ^ i * Y ^ d ⊆ E) : P K E (Ideal.span S ^ j) ⊤ := by
  obtain ⟨A, hA⟩ : ∃ A, A = Ideal.span S := ⟨_, rfl⟩
  have sp : ∀ i d, Ideal.span (S ^ i * Y ^ d) = A ^ i * m ^ d := fun i d => by
    rw [hA, e, ← Ideal.span_mul_span]
    exact (congrArg₂ (· * ·) (Submodule.span_pow S i) (Submodule.span_pow Y d)).symm
  rw [← hA] at hB ⊢
  have inner : ∀ i < j, P K E (A ^ j) (A ^ (i + 1)) → ∀ d ≤ B, P K E (A ^ j) (A ^ (i + 1) ⊔ A ^ i * m ^ d) := by
    intro i hi h d hd
    induction hd using Nat.decreasingInduction with
    | self =>
      have : A ^ i * m ^ B ≤ A ^ (i + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mono_right hB
      rwa [sup_eq_left.2 this]
    | of_succ d hd ih =>
      have := w260479 hm ih ((w252397 hS i).mul (w252397 hY d)) (hE i hi d hd) fun g hg r hr => Ideal.mem_sup_right (by
        rw [pow_succ m, ← mul_assoc, mul_comm r]
        exact Ideal.mul_mem_mul (sp i d ▸ Ideal.subset_span hg) hr)
      have w702372 : m ^ (d + 1) ≤ m ^ d := Ideal.pow_le_pow_right (Nat.le_succ d)
      have l1 : A ^ i * m ^ (d + 1) ≤ A ^ i * m ^ d := Ideal.mul_mono_right w702372
      rwa [sp, sup_assoc, sup_eq_right.2 l1] at this
  have w542889 : ∀ i ≤ j, P K E (A ^ j) (A ^ i) := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨0, Fin.elim0, fun i => i.elim0, fun _ _ _ i => i.elim0, fun f hf => mem_sup_left hf⟩
    | of_succ i hi ih =>
      have := inner i hi ih 0 (Nat.zero_le _)
      have w702372 : A ^ (i + 1) ≤ A ^ i := Ideal.pow_le_pow_right (Nat.le_succ i)
      rwa [pow_zero, mul_one, sup_eq_right.2 w702372] at this
  have := w542889 0 (Nat.zero_le _)
  rwa [pow_zero, Ideal.one_eq_top] at this
end

theorem v455516 {k K : Type} [Field k] [Field K] [Algebra k K] (U : Submodule k K) {a : K}
    (h : a ∈ IntermediateField.adjoin k {a | ∃ g ∈ (U : Set K), ∃ g' ∈ (U : Set K), a = g / g'}) : ∃ c : ℕ, ∃ w ∈ U ^ c, w ≠ 0 ∧ w * a ∈ U ^ c := by
  have o : ∀ c : k, algebraMap k K c ∈ U ^ 0 := fun c => by
    rw [pow_zero]
    exact Submodule.algebraMap_mem c
  have w802905 : (1 : K) ∈ U ^ 0 := map_one (algebraMap k K) ▸ o 1
  have mm : ∀ {c d : ℕ} {x y : K}, x ∈ U ^ c → y ∈ U ^ d → x * y ∈ U ^ (c + d) := fun hx hy => by
    rw [pow_add]
    exact mul_mem_mul hx hy
  induction h using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, hg, g', hg', rfl⟩ := hx
    by_cases z : g' = 0
    · exact ⟨0, 1, w802905, one_ne_zero, by rw [z, div_zero, mul_zero]; exact zero_mem _⟩
    · exact ⟨1, g', by rwa [pow_one], z, by rwa [pow_one, mul_div_cancel₀ _ z]⟩
  | algebraMap x => exact ⟨0, 1, w802905, one_ne_zero, by rw [one_mul]; exact o x⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, w, h1, h2, h3⟩ := hx
    obtain ⟨d, v, h4, h5, w911673⟩ := hy
    refine ⟨c + d, w * v, mm h1 h4, mul_ne_zero h2 h5, ?_⟩
    rw [show w * v * (x + y) = w * x * v + w * (v * y) by ring]
    exact add_mem (mm h3 h4) (mm h1 w911673)
  | inv x _ hx =>
    obtain ⟨c, w, h1, h2, h3⟩ := hx
    by_cases z : x = 0
    · exact ⟨c, w, h1, h2, by rw [z, inv_zero, mul_zero]; exact zero_mem _⟩
    · exact ⟨c, w * x, h3, mul_ne_zero h2 z, by rwa [mul_inv_cancel_right₀ z]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, w, h1, h2, h3⟩ := hx
    obtain ⟨d, v, h4, h5, w911673⟩ := hy
    refine ⟨c + d, w * v, mm h1 h4, mul_ne_zero h2 h5, ?_⟩
    rw [mul_mul_mul_comm]
    exact mm h3 w911673

section
open MvPowerSeries
variable {K : Type} [Field K] {q : ℕ}
theorem w125775 (g : MvPowerSeries (Fin q) K) (w586492 : coeff 0 g = 0) : g ∈ Ideal.span (range X) := by
  have ch : ∀ γ : Fin q →₀ ℕ, γ ≠ 0 → ∃ i, γ i ≠ 0 := fun γ h => Finsupp.ne_iff.1 h
  choose c hc using ch
  let p : Fin q → MvPowerSeries (Fin q) K := fun i γ => if h : γ ≠ 0 then if c γ h = i then coeff γ g else 0 else 0
  have hp : ∀ i γ, coeff γ (p i) = if h : γ ≠ 0 then if c γ h = i then coeff γ g else 0 else 0 := fun _ _ => rfl
  have e : g = ∑ i, p i := by
    ext γ
    rw [map_sum]
    by_cases h : γ = 0
    · rw [Finset.sum_eq_zero fun i _ => (hp i γ).trans (dif_neg (not_not.2 h)), h, w586492]
    · rw [Finset.sum_congr rfl fun i _ => (hp i γ).trans (dif_pos h), Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [e]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨r, hr⟩ : X i ∣ p i := X_dvd_iff.2 fun γ h => by
    rw [hp]
    split_ifs with h1 h2
    · exact absurd (h2 ▸ h) (hc γ h1)
    · rfl
    · rfl
  rw [hr]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
theorem v807956 (r : MvPowerSeries (Fin q) K) : ∃ c : K, r - algebraMap K _ c ∈ Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K)) :=
  ⟨constantCoeff r, w125775 _ (by
    rw [← c_eq_algebraMap, map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_C, sub_self])⟩
theorem v121985 {S : Set (MvPowerSeries (Fin q) K)} {a : ℕ} (h : ∀ s ∈ S, (a : ℕ∞) ≤ s.order) (j : ℕ) :
    ∀ f ∈ Ideal.span S ^ j, ((a * j : ℕ) : ℕ∞) ≤ f.order := by
  have h1 : ∀ f ∈ Ideal.span S, (a : ℕ∞) ≤ f.order := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => rw [order_zero]; exact le_top
    | add x y _ _ hx hy => exact (le_min hx hy).trans min_order_le_add
    | smul r x _ hx => exact (hx.trans le_add_self).trans (le_order_mul (f := r) (g := x))
  induction j with
  | zero => intro f _; rw [mul_zero]; exact bot_le
  | succ j ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) fun x y hx hy => (le_min hx hy).trans min_order_le_add
    rw [mul_add, mul_one, Nat.cast_add]
    exact (add_le_add (ih x hx) (h1 y hy)).trans le_order_mul
theorem low (hq : 0 < q) (D : ℕ) {n : ℕ} (J : Ideal (MvPowerSeries (Fin q) K)) (w513829 : ∀ f ∈ J, (D : ℕ∞) ≤ f.order)
    (g : Fin n → MvPowerSeries (Fin q) K) (h : ∀ f, f ∈ J.restrictScalars K ⊔ span K (range g)) : (D + q - 1).choose q ≤ n := by
  rcases D with _ | D
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
  obtain ⟨ι, hι⟩ : ∃ ι, ι = (Finset.univ : Finset (Option (Fin q))).finsuppAntidiag D := ⟨_, rfl⟩
  have cd : ι.card = (D + 1 + q - 1).choose q := by
    rw [hι, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      show q + 1 + D - 1 = D + q by omega, show D + 1 + q - 1 = D + q by omega, Nat.choose_symm_add]
  have w942729 : ∀ f : ι, f.1 none + f.1.some.degree = D := fun f => by
    have := (Finset.mem_finsuppAntidiag.1 (hι.le f.2)).1
    rw [Finsupp.degree_eq_sum, ← this]
    exact (Fintype.sum_option f.1).symm
  have inj : Function.Injective fun f : ι => f.1.some := fun f f' e => by
    have e' : f.1.some = f'.1.some := e
    have h1 := w942729 f
    have h2 := w942729 f'
    rw [e'] at h1
    ext o
    rcases o with _ | o
    · omega
    · exact DFunLike.congr_fun e' o
  let π : MvPowerSeries (Fin q) K →ₗ[K] ι → K := LinearMap.pi fun f => coeff f.1.some
  have top : span K (range (π ∘ g)) = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    have e : π (Function.extend (fun f : ι => f.1.some) v 0) = v := funext fun f => inj.extend_apply v 0 f
    obtain ⟨y, hy, z, hz, e'⟩ := Submodule.mem_sup.1 (h (Function.extend (fun f : ι => f.1.some) v 0))
    have w253539 : π y = 0 := funext fun f => coeff_of_lt_order (lt_of_lt_of_le (by
      have := w942729 f
      exact_mod_cast (show f.1.some.degree < D + 1 by omega)) (w513829 y hy))
    rw [← e, ← e', map_add, w253539, zero_add, range_comp, ← Submodule.map_span]
    exact mem_map_of_mem hz
  have := finrank_le_of_span_eq_top top
  rwa [finrank_fintype_fun_eq_card, Fintype.card_coe, cd, Fintype.card_fin] at this
theorem lead (φ s : MvPowerSeries (Fin q) K) (γ : Fin q →₀ ℕ) (h : ∀ γ' : Fin q →₀ ℕ, γ'.degree < γ.degree → coeff γ' s = 0) :
    coeff γ (φ * s) = constantCoeff φ * coeff γ s := by
  rw [coeff_mul, Finset.sum_eq_single (0, γ) (fun p hp ne => ?_) fun hp => (hp (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add γ))).elim,
    coeff_zero_eq_constantCoeff_apply]
  have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have p0 : p.1.degree ≠ 0 := fun z => by
    have z' := (Finsupp.degree_eq_zero_iff _).1 z
    rw [z', zero_add] at e
    exact ne (Prod.ext z' e)
  rw [h p.2 (by rw [← e, map_add]; omega), mul_zero]
theorem v655071 {F : Type} [Field F] [Algebra F K] (τ : F →+* MvPowerSeries (Fin q) K) (hτ : ∀ f, constantCoeff (τ f) = algebraMap F K f)
    {n r : ℕ} (g : Fin n → MvPowerSeries (Fin q) K) (hg : v658437 g) (w : Fin n → K) (hw : ∀ l, w l ≠ 0) (u : Fin r → K) (hu : LinearIndependent F u)
    (V : Submodule F K) [FiniteDimensional F V] (Z : Set (MvPowerSeries (Fin q) K))
    (w512847 : ∀ c : Fin n × Fin r → F, ∑ p, τ (c p) * (C (u p.2) * (C (w p.1) * g p.1)) ∈ Z) (hV : ∀ s ∈ Z, ∀ γ, coeff γ s ∈ V)
    (G : Set (Fin q →₀ ℕ)) (fin : G.Finite)
    (hG : ∀ s ∈ Z, ∀ γ, coeff γ s ≠ 0 → (∀ γ', coeff γ' s ≠ 0 → toDegLex γ ≤ toDegLex γ') → γ ∈ G) : r * n ≤ G.ncard * finrank F V := by
  let T : (Fin n × Fin r → F) →+ MvPowerSeries (Fin q) K :=
    { toFun := fun c => ∑ p, τ (c p) * (C (u p.2) * (C (w p.1) * g p.1))
      map_zero' := Finset.sum_eq_zero fun p _ => by rw [Pi.zero_apply, map_zero, zero_mul]
      map_add' := fun a b => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] }
  have hT : ∀ c, T c = ∑ p, τ (c p) * (C (u p.2) * (C (w p.1) * g p.1)) := fun _ => rfl
  have w605006 : ∀ (f : F) c, T (f • c) = τ f * T c := fun f c => by
    simp only [hT, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  have w769206 : ∀ c, T c = 0 → c = 0 := fun c h => by
    have cc : ∀ l, constantCoeff ((∑ i, τ (c (l, i)) * C (u i)) * C (w l)) = 0 → ∀ i, c (l, i) = 0 := fun l z => by
      simp only [map_mul, map_sum, hτ, constantCoeff_C, ← Algebra.smul_def] at z
      exact Fintype.linearIndependent_iff.1 hu _ ((mul_eq_zero.1 z).resolve_right (hw l))
    have := hg (fun l => (∑ i, τ (c (l, i)) * C (u i)) * C (w l)) (fun l => by
      by_cases z : constantCoeff ((∑ i, τ (c (l, i)) * C (u i)) * C (w l)) = 0
      · exact .inl (by simp only [cc l z, map_zero, zero_mul, Finset.sum_const_zero])
      · exact .inr (isUnit_iff_constantCoeff.2 (Ne.isUnit z))) (by
      rw [← h, hT, Fintype.sum_prod_type]
      simp only [Finset.sum_mul, mul_assoc])
    funext p
    exact cc p.1 (by rw [show _ = _ from this p.1, map_zero]) p.2
  have := up (F := F) (fun γ : DegLex (Fin q →₀ ℕ) => (coeff (R := K) (ofDegLex γ)).toAddMonoidHom.comp T) V (fun γ c => hV _ (w512847 c) _)
    (fun γ f c h => by
      show coeff (ofDegLex γ) (T (f • c)) = f • coeff (ofDegLex γ) (T c)
      rw [w605006, lead (τ f) (T c) _ fun γ' l => h (toDegLex γ') (Finsupp.DegLex.lt_iff.2 (.inl l)), hτ, Algebra.smul_def])
    (fun c h => w769206 c (MvPowerSeries.ext fun γ => h (toDegLex γ))) (fin.toFinset.map toDegLex.toEmbedding) ⊤
    fun c _ γ h1 h2 => Finset.mem_map.2 ⟨ofDegLex γ, fin.mem_toFinset.2 (hG _ (w512847 c) _ h1 fun γ' l => h2 (toDegLex γ') l), rfl⟩
  rwa [finrank_top, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Finset.card_map,
    ← Set.ncard_eq_toFinset_card G fin, mul_comm n] at this
end

end w803620.w254386
