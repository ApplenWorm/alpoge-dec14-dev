import P.M29378
import P.M10249

set_option autoImplicit false
noncomputable section
namespace w299695.U.w662984
open w810138 Matrix w299695.U.w554999 w299695.w434710 Module Function
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def w238639 (𝔥 : Lie (j * g)) (i : Fin j) : Lie g where
  carrier := {A | φ ℚ (Pi.single i A) ∈ 𝔥}
  add_mem' a b := by rw [Set.mem_setOf_eq, Pi.single_add, map_add]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, Pi.single_zero, map_zero]; exact zero_mem _
  smul_mem' c A a := by rw [Set.mem_setOf_eq, Pi.single_smul, map_smul]; exact 𝔥.smul_mem c a
  lie_mem' {A B} a b := by
    show φ ℚ (Pi.single i (A * B - B * A)) ∈ 𝔥
    rw [Pi.single_sub, Pi.single_mul, Pi.single_mul, map_sub, map_mul, map_mul]
    exact 𝔥.lie_mem a b
variable {𝔥 : Lie (j * g)} {i : Fin j}
theorem w263492 {R R' : Type} [CommRing R] [CommRing R'] (f : R → R') (h : f 0 = 0) (A : v460876 g R) :
    (φ R (Pi.single i A)).map f = φ R' (Pi.single i (A.map f)) := (w613309 _ _ h _).trans (congrArg _ (funext fun k =>
  Pi.apply_single (fun _ (A : v460876 g R) => A.map f) (fun _ => Matrix.map_zero _ h) i A k))
theorem w382963 (Y : v460876 g ℝ) : Y ∈ w398963 (w238639 𝔥 i) ↔ φ ℝ (Pi.single i Y) ∈ w398963 𝔥 := by
  simp only [w990276]
  exact forall_congr' fun l => by rw [w263492 _ (map_zero l)]; rfl
theorem w655865 {q : Fin j → w300491 g} (hq : ∀ k, q k ∈ w499241 g) (h : w496948 𝔥 (w283160 q)) : w496948 (w238639 𝔥 i) (q i) := by
  refine ⟨hq i, fun A hA => by simpa using (w505702 _).1 (h.2.1 _ hA) i, fun A hA => (w382963 _).2 ?_⟩
  have := h.2.2 _ hA
  rw [w609088 hq, toR, w263492 _ Rat.cast_zero, ← map_mul, ← map_mul, ← map_sub, ← Pi.single_mul_right,
    ← Pi.single_mul_left, ← Pi.single_sub] at this
  exact this
theorem w215508 {p : Fin j → w300491 g} (hp : ∀ k, p k ∈ w499241 g) {τ : w300491 g} (h : τ ∈ w499241 g) (k) : update p i τ k ∈ w499241 g := by
  rw [update_apply]; split_ifs; exacts [h, hp k]
theorem w771837 {p : Fin j → w300491 g} (hp : ∀ k, p k ∈ w499241 g) {τ τ' : w300491 g} (h : τ ∈ w499241 g) (h' : τ' ∈ w499241 g) :
    τ' ∈ v460018 (w238639 𝔥 i) τ ↔ w283160 (update p i τ') ∈ v460018 𝔥 (w283160 (update p i τ)) := by
  have e : w040329 (w283160 (update p i τ')) - w040329 (w283160 (update p i τ)) = φ ℝ (Pi.single i (w040329 τ' - w040329 τ)) := by
    rw [w609088 (w215508 hp h), w609088 (w215508 hp h'), ← map_sub]
    refine congrArg _ (funext fun k => ?_)
    by_cases hk : k = i
    · simp [hk]
    · simp [hk]
  exact ⟨fun a => ⟨w419421 (w215508 hp h'), e ▸ (w382963 _).1 a.2⟩, fun a => ⟨h', (w382963 _).2 (e ▸ a.2)⟩⟩
theorem w291837 (w079641 : v972529) (δ : Fin j → w467740 g) {w643958 : Lie (j * g)} (h : w773707 (v886128 (w754387 δ).1) 𝔥 w643958) :
    w773707 (v886128 (δ i).1) (w238639 𝔥 i) (w238639 w643958 i) := fun A => (h _).trans (by
  rw [show v886128 (w754387 δ).1 = φ ℚ fun k => v886128 (δ k).1 from w613309 _ _ Int.cast_zero _,
    w974903 _ fun k => SymplecticGroup.symplectic_det ((w079641 g).2.1 (δ k)).1, ← map_mul, ← map_mul, ← Pi.single_mul_right,
    ← Pi.single_mul_left]
  rfl)
theorem v738330 (f : w409063) {M : ℕ} {𝒯} (hl : w816164 g M 𝒯) {V : Set (w300491 g)} (hV : Sub M V) {ι : Type} [Countable ι]
    (Z : ι → Set (w300491 g)) (w512847 : ∀ a, v556251 (w500648 M) (Z a)) (h : ∀ τ ∈ V, ∃ a, τ ∈ Z a) : ∃ a, V ⊆ Z a := by
  by_contra! n
  have : ∀ a, ∃ (k : ℕ) (P : MvPolynomial (w529675 g M) ℂ), P.IsHomogeneous k ∧ (∀ τ ∈ Z a, MvPolynomial.eval (w814753 M τ) P = 0) ∧
      ∃ τ ∈ V, MvPolynomial.eval (w814753 M τ) P ≠ 0 := fun a => by
    obtain ⟨T, t, e⟩ := w512847 a
    obtain ⟨τ, a1, a2⟩ := Set.not_subset.1 (n a)
    obtain ⟨T', -, e'⟩ := hV.1
    by_contra! H
    refine a2 (e ▸ ⟨(e'.subset a1).1, fun F hF => ?_⟩)
    obtain ⟨k, P, p1, -, rfl⟩ := t hF
    exact H k P p1 (fun x hx => (e.subset hx).2 _ hF) τ a1
  choose k P p1 p2 w042049 using this
  obtain ⟨q, w087246, w105579⟩ := (f.w508321 _ _ _ _ _ (f.w505413 g M 𝒯 hl)).1 V _ hV
    (Set.countable_range fun x : ι × (w529675 g M →₀ ℕ) => (P x.1).coeff x.2)
  obtain ⟨a, ha⟩ := h q w087246
  obtain ⟨τ, t1, t2⟩ := w042049 a
  exact t2 ((w105579 t1).2 _ ⟨k a, P a, p1 a, fun m => ⟨(a, m), rfl⟩, rfl⟩ (p2 a q ha))

theorem low (f : w409063) (w285968 : w129794) (alg : w773193) : w687506 := by
  intro g j M V p k hl hV hp hk h
  have w743629 : V ⊆ w499241 g := fun τ hτ => let ⟨_, _, e⟩ := hV.1; (e.subset hτ).1
  have hs : ∀ i, p i ∈ w499241 g := fun i => w743629 (hp i)
  have w079641 := f.w586532
  have ad : ∀ {G : ℕ} {x : w300491 G}, x ∈ w499241 G → w668408 (v804134 x) x := fun hx => ((w285968 _).2.2.2.2 _ hx).1
  have w831843 : ∀ {G : ℕ} {x : w300491 G} {𝔪}, w668408 𝔪 x → w496948 𝔪 x := fun hx => ((f.w978231 _ _).2.1 _ hx).1
  have w931097 : ∀ i, k ≤ w457948 (w238639 (v804134 (w283160 p)) i) (p i) := fun i => by
    choose 𝔪 w944744 using fun γ : w467740 (j * g) => (f.w888149 _ _ ((w079641 _).2.1 γ).1).1 (v804134 (w283160 p))
    let Y : w467740 (j * g) → w300491 g → Prop := fun γ τ => τ ∈ w499241 g ∧ w668408 (𝔪 γ) (w283160 (update p i τ)) ∧
      w457948 (𝔪 γ) (w283160 (update p i τ)) = sd (w283160 p)
    have w370372 : ∀ γ τ, Y γ τ → w496948 (w238639 (𝔪 γ) i) τ := fun γ τ y => by
      simpa using w655865 (i := i) (w215508 hs y.1) (w831843 y.2.1)
    haveI : Countable (v460876 (j * g) ℤ) := inferInstanceAs (Countable (w613553 (j * g) → w613553 (j * g) → ℤ))
    obtain ⟨⟨γ, hγ⟩, c⟩ := v738330 f hl.1 hV (fun a : {γ // ∃ τ, Y γ τ} => w059429 (w006465 g M) (v460018 (w238639 (𝔪 a.1) i) a.2.choose))
      (fun a => ((alg g M _ hl.1).1 _ _ (w370372 _ _ a.2.choose_spec)).1.1) fun τ hτ => by
        obtain ⟨γ, -, x, hx, e⟩ := h (update p i τ) fun l => by rw [update_apply]; split_ifs; exacts [hτ, hp l]
        obtain ⟨n0, d, -, a, -⟩ := (f.w978231 _ _).2.1 _ (ad (w419421 hs))
        obtain ⟨-, -, w747348, -, w583709⟩ := ((f.w888149 _ _ ((w079641 _).2.1 γ).1).2.2 _ _ (w944744 γ)).2.2 x hx.1
        rw [← (w079641 _).1, ← e] at w747348 w583709
        have y : Y γ τ := ⟨w743629 hτ, w747348 ((a x).1 hx), w583709.trans ((f.w223854 _ _ _ n0).2.1 x (d ▸ hx)).2.2⟩
        have y' := (⟨τ, y⟩ : ∃ τ, Y γ τ).choose_spec
        exact ⟨⟨γ, τ, y⟩, 1, one_mem _, τ, (w771837 hs y'.1 y.1).2 ⟨y.2.1.1, sub_mem y.2.1.2.2 y'.2.1.2.2⟩,
          (w115685 w079641 τ).symm⟩
    have y := hγ.choose_spec
    dsimp only at c
    generalize hγ.choose = τ₁ at c y
    obtain ⟨δ, -, τ₂, t, e⟩ := c (hp i)
    have k₁ := (hk _ _ (w370372 γ τ₁ y) c).trans_eq ((f.w223854 _ _ _ (w370372 γ τ₁ y)).2.1 τ₂ t).2.2.symm
    have w := (w771837 hs y.1 t.1).1 t
    obtain ⟨n₂, -, m₂⟩ := (f.w223854 _ _ _ (w831843 y.2.1)).2.1 _ w
    have w137746 : w913766 (v886128 (w754387 (update 1 i δ)).1) (w283160 (update p i τ₂)) = w283160 p := by
      rw [← (w079641 _).1, w114345 w079641 _ (w215508 hs t.1)]
      refine congrArg _ (funext fun l => ?_)
      by_cases hl : l = i
      · rw [hl, update_self, update_self, e]
      · rw [update_of_ne hl, update_of_ne hl]; exact w115685 w079641 _
    obtain ⟨c₁, c₂, -⟩ := (f.w888149 _ _ ((w079641 _).2.1 (w754387 (update 1 i δ))).1).2.1 _ w.1
    rw [w137746] at c₁ c₂
    have le : v804134 (w283160 (update p i τ₂)) ≤ 𝔪 γ := sInf_le (by simpa using add_mem w.2 y.2.1.2.2)
    have r := ((f.w223854 _ _ _ n₂).2.2.2.1 _ (w831843 (ad w.1))).1.1 ((((f.w223854 _ _ _ (w831843 (ad w.1))).2.2.2.1 _ n₂).2
      fun x hx => ⟨hx.1, w627527 le hx.2⟩).2 (m₂.trans (y.2.2.trans c₂)).le).ge
    have c₃ := w291837 (i := i) w079641 _ c₁
    rw [update_self] at c₃
    have m₃ := (((f.w888149 _ _ ((w079641 _).2.1 δ).1).2.2 _ _ c₃).2.2 τ₂ t.1).2.2.2.2
    rw [← (w079641 _).1, ← e] at m₃
    rw [m₃]
    refine k₁.trans (Nat.div_le_div_right (Submodule.finrank_mono fun X hX => ⟨(w382963 _).2 (r ⟨(w382963 _).1 hX.1,
      (w894610 (w215508 hs t.1) _).2 fun l => ?_⟩), hX.2⟩))
    by_cases hl : l = i
    · rw [hl, update_self, Pi.single_eq_same]; exact hX.2
    · rw [Pi.single_eq_of_ne hl]; exact zero_mem _
  have h₁ : ∑ i, finrank ℝ ↥(w398963 (w238639 (v804134 (w283160 p)) i) ⊓ v034485 (p i)) ≤ finrank ℝ ↥(w398963 (v804134 (w283160 p)) ⊓ v034485 (w283160 p)) := by
    rw [← finrank_pi_fintype]
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _ ((φ ℝ).toLinearMap.comp
      (LinearMap.pi fun i => (Submodule.subtype _).comp (LinearMap.proj i))) fun X => ⟨?_, (w894610 hs _).2 fun i => (X i).2.2⟩)
      fun X Z e => funext fun i => Subtype.ext (congrFun (w783288 _ (congrArg Subtype.val e)) i)
    show φ ℝ (fun i => (X i).1) ∈ w398963 (v804134 (w283160 p))
    rw [← Finset.univ_sum_single fun i => (X i).1, map_sum]
    exact sum_mem fun i _ => (w382963 _).1 (X i).2.1
  have h₂ := Finset.card_nsmul_le_sum Finset.univ _ (k * 2) fun i _ => (Nat.le_div_iff_mul_le two_pos).1 (w931097 i)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc] at h₂
  exact (Nat.le_div_iff_mul_le two_pos).2 (h₂.trans h₁)
theorem w361507 (f : w409063) (w285968 : w129794) (alg : w773193) : w190331 := fun _ => low f w285968 alg

end w299695.U.w662984
