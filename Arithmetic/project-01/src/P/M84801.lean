import P.M82912
import P.M52004
import P.M57288

namespace w595962

open w242173.K w123946 w807688 w823596 CategoryTheory AlgebraicGeometry

variable {g k c : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem w958187 (X : w544855 g k Γ) (c₀ : c ≠ 0) {S T : Set (w811617 (Fin g) ⧸ X.lattice)}
    (h : ∀ y ∈ S, c • y ∈ T) : S.encard ≤ T.encard * ((c * k) ^ g * (c * k) ^ g : ℕ) := by
  have n₀ : (0 : ℤ) < (c * k : ℕ) := Nat.cast_pos.2 (mul_ne_zero c₀ X.ne_zero).bot_lt
  have w174628 : ∀ y : w811617 (Fin g) ⧸ X.lattice, c • y = 0 → ∃ b : w529675 (Fin g) (c * k), y = (k • w837989 b : w811617 (Fin g)) := by
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨l, hl⟩ := w663529.w230604.1 (X.le ((QuotientAddGroup.eq_zero_iff (c • a)).1 hy))
    let r (z : ℤ) : Fin (c * k) := ⟨(z % (c * k : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ n₀.ne')).2
      (Int.emod_lt_of_pos _ n₀)⟩
    have hr : ∀ (x : ℚ) (z : ℤ), c • x = z →
        x - k • ((r z : ℕ) / (c * k : ℕ) : ℚ) = k • ((z / (c * k : ℕ) : ℤ) : ℚ) := fun x z e => by
      have e₁ : ((r z : ℕ) : ℚ) = z - (c * k : ℕ) * (z / (c * k : ℕ) : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ n₀.ne'), Int.emod_def]
        push_cast
        rfl
      have c₁ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c₀
      have k₁ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 X.ne_zero
      rw [e₁, ← e, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul (α := ℚ)]
      field_simp
      ring
    refine ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    convert X.exponent _ (w663529.w230604.2 ⟨(fun i => l.1 i / (c * k : ℕ), fun i => l.2 i / (c * k : ℕ)), rfl⟩) using 1
    exact Prod.ext (funext fun i => hr _ _ (congrFun (congrArg Prod.fst hl) i))
      (funext fun i => hr _ _ (congrFun (congrArg Prod.snd hl) i))
  let f (x : (w811617 (Fin g) ⧸ X.lattice) × w529675 (Fin g) (c * k)) : w811617 (Fin g) ⧸ X.lattice :=
    Function.invFun (c • ·) x.1 + (k • w837989 x.2 : w811617 (Fin g))
  refine (Set.encard_le_encard (t := f '' T ×ˢ Set.univ) fun y hy => ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨b, hb⟩ := w174628 (y - Function.invFun (c • ·) (c • y)) (by
      rw [smul_sub, show c • Function.invFun (c • ·) (c • y) = c • y from Function.invFun_eq ⟨y, rfl⟩, sub_self])
    exact ⟨(c • y, b), ⟨h y hy, trivial⟩, (sub_eq_iff_eq_add'.1 hb).symm⟩
  · simp [Set.encard_prod]

private def v478784 (c B : ℕ → ℕ) (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * x.1 * c (G + x.1), x.2 * (B (G + x.1) + (c (G + x.1) * x.1) ^ G * (c (G + x.1) * x.1) ^ G + 1))

private theorem w975252 (c B : ℕ → ℕ) (G j : ℕ) (x : ℕ × ℕ) : x.2 ≤ ((v478784 c B G)^[j] x).2 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (ih (v478784 c B G x))

private theorem w538388 {c B : ℕ → ℕ} (hc : Computable c) (hB : Computable B) :
    Computable fun G => ((v478784 c B G)^[G + 1] (1, 1)).2 :=
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := w686899.v206528 .snd
  have a : Computable fun x : ℕ × ℕ × ℕ => c (x.1 + x.2.1) := hc.comp (w686899.add .fst k)
  have b : Computable fun x : ℕ × ℕ × ℕ => B (x.1 + x.2.1) := hB.comp (w686899.add .fst k)
  have p : Computable fun x : ℕ × ℕ × ℕ => (c (x.1 + x.2.1) * x.2.1) ^ x.1 := w686899.pow (w686899.mul a k) .fst
  w686899.snd (w686899.iterate (h := v478784 c B)
    ((w686899.mul (w686899.mul k k) a).pair (w686899.mul (w686899.snd .snd) (w686899.add (w686899.add b (w686899.mul p p)) (.const 1)))) .succ (.const _))

private theorem w352552 (restrict : w436017) {c B : ℕ → ℕ} (c₀ : ∀ t, c t ≠ 0)
    (h : ∀ t g k (X : w544855 g k ⊤), g + k ≤ t → X.v144756.encard ≤ B t ∨
      ∃ p, X.w826904 p (c t) ∧ ∀ y ∈ X.v144756, ∃ a, c t • y = (p a : w811617 (Fin g)))
    (G j a : ℕ) (X : w544855 g k ⊤) (hG : g ≤ G) (hj : g < j) :
    a * X.v144756.encard ≤ ((v478784 c B G)^[j] (k, a)).2 := by
  induction j generalizing g k a with
  | zero => omega
  | succ j ih =>
    rcases h (G + k) g k X (by omega) with b | ⟨p, hp, inside⟩
    · refine (mul_le_mul_right b _).trans ?_
      rw [← Nat.cast_mul, Nat.cast_le]
      exact (Nat.mul_le_mul_left _ (le_add_right le_self_add)).trans (w975252 c B G j (v478784 c B G (k, a)))
    obtain ⟨g', lt, Y, hY⟩ := restrict g k _ _ X p (c₀ _) hp
    refine le_trans ?_ (ih (v478784 c B G (k, a)).2 Y (by omega) (by omega))
    refine (mul_le_mul_right ((w958187 X (c₀ (G + k)) (T := {y ∈ X.v144756 | ∃ a, y = (p a : w811617 (Fin g))})
      fun y hy => ⟨fun σ => by rw [map_nsmul, hy σ], inside y hy⟩).trans (mul_le_mul_left hY _)) _).trans ?_
    rw [mul_comm Y.v144756.encard, ← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le_add_right (le_add_left ?_)))) _
    have := (mul_ne_zero (c₀ (G + k)) X.ne_zero).bot_lt
    gcongr

private theorem w344210 {K : w870640} (A : w589644 K) : {P : w300491 A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    {P : w207321 A | IsOfFinAddOrder P ∧ ∀ s : v419327 K, s • P = P}.encard := by
  refine Set.encard_le_encard_of_injOn (f := w300491.map A (algebraMap K w340002) rfl)
    (fun P hP => ⟨AddMonoidHom.isOfFinAddOrder _ hP, fun s => w300491.ext ?_⟩) fun P _ Q _ e => w300491.ext ?_
  · change w756521 (s.1 : w340002 →+* w340002) ≫ w756521 (algebraMap K w340002) ≫ P.v207258 = w756521 (algebraMap K w340002) ≫ P.v207258
    rw [← Category.assoc, w756521, w756521, ← Spec.map_comp, ← CommRingCat.ofHom_comp, w815726]
  · have : Flat (w756521 (algebraMap K w340002)) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    have : Surjective (w756521 (algebraMap K w340002)) := ⟨Function.surjective_to_subsingleton _⟩
    have := Flat.epi_of_flat_of_surjective (w756521 (algebraMap K w340002))
    exact (cancel_epi (w756521 (algebraMap K w340002))).1 (congrArg w300491.v207258 e)

theorem w036698 (start : w941755) (induced : w482153) (zero : w470843)
    (restrict : w436017) {r B : ℕ → ℕ} (dense : ∀ t, r t ≠ 0 ∧ Even (r t) ∧
      ∀ g k (X : w544855 g k ⊤), g + k ≤ t → X.w948751 (r t) → X.v144756.encard ≤ B t) :
    ∃ t : ℕ → ℕ → ℕ, (Computable r ∧ Computable B → Computable₂ t) ∧ ∀ g d, w296817 g d (t g d) := by
  obtain ⟨D, hD, start⟩ := start
  obtain ⟨H, hH, zero⟩ := zero
  obtain ⟨T, hT, bound⟩ : ∃ T : ℕ → ℕ, (Computable r ∧ Computable B → Computable T) ∧
      ∀ G g (X : w544855 g 1 ⊤), g ≤ G → X.v144756.encard ≤ T G := by
    refine ⟨_, fun hc => w538388 (c := fun t => (H (t + r t)).factorial)
      (w686899.v038148 (hH.comp (w686899.add .id hc.1))) hc.2, fun G g X hg => ?_⟩
    refine le_trans (by simp) (w352552 restrict (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => ?_)
      G (G + 1) 1 X hg (by omega))
    exact (em _).imp ((dense t).2.2 g k X ht) (zero g k _ _ _ X (by omega) (dense t).1 (dense t).2.1)
  refine ⟨fun g d => T (8 * g * D (g + d)), fun hc => (hT hc).comp
    (w686899.mul (w686899.mul (.const 8) .fst) (hD.comp (w686899.add .fst .snd))), fun g d K _ A hK hA => ?_⟩
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := start (g + d) K A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := induced _ Γ X i₀
  have k := hX.trans (hY.trans (bound (8 * g * D (g + d)) _ Y (by gcongr)))
  exact ⟨(w344210 A).trans k, k⟩

theorem w689173 (start : w941755) (induced : w482153) (zero : w470843)
    (restrict : w436017) (dense : w778614) : w162665 := by
  refine ⟨fun ⟨e, C, h⟩ g d => ?_, fun ⟨e, C, he, hC, h⟩ => ?_⟩ <;> obtain ⟨r, B, hc, dense⟩ := dense e C h <;>
    obtain ⟨t, ht, k⟩ := w036698 start induced zero restrict dense
  exacts [⟨_, k g d⟩, ⟨t, ht (hc he hC), k⟩]

end w595962
