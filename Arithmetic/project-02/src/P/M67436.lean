import P.M83913

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208.w438592.v911848.w024529

theorem w563794 (hB : w589792) {L : Type} [Field L] {g : ℕ} (C : w569116 L g)
    (hC : C.v225906) : IsNoetherianRing C.ring := by
  have hfg : C.ring.FG := Subalgebra.fg_def.2
    ⟨_, (Set.finite_Iic (4 * g + 1)).image C.f, ((hB L g C hC).2.2.2.1).symm⟩
  have := (Subalgebra.fg_iff_finiteType C.ring).1 hfg
  exact Algebra.FiniteType.isNoetherianRing L C.ring

variable {L : Type} [Field L]

private theorem w236355 {u v : L⸨X⸩} (w573381 : v ≠ 0) (h : u.order = v.order) :
    u - (u.coeff u.order / v.coeff v.order) • v = 0 ∨
      u.order < (u - (u.coeff u.order / v.coeff v.order) • v).order := by
  set c := u.coeff u.order / v.coeff v.order with hc
  set d := u - c • v with w760176
  by_cases hd : d = 0
  · exact Or.inl hd
  refine Or.inr (lt_of_not_ge fun hle => (HahnSeries.coeff_order_eq_zero.not.2 hd) ?_)
  have hsplit : ∀ i, d.coeff i = u.coeff i - c * v.coeff i := fun i => by
    rw [w760176, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
  rw [hsplit]
  rcases hle.lt_or_eq with hlt | heq
  · have e1 : u.coeff d.order = 0 := HahnSeries.coeff_eq_zero_of_lt_order hlt
    have e2 : v.coeff d.order = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by rw [← h]; exact hlt)
    rw [e1, e2, mul_zero, sub_zero]
  · have w961853 : v.coeff v.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.2 w573381
    rw [heq, hc, h, div_mul_cancel₀ _ w961853, sub_self]

private theorem w845194 {A : Type} [CommRing A] [Algebra L A] (x : A) {a : ℕ} (z : Fin a → A)
    (h : ∀ w : A, w ∈ Submodule.span L (Set.range z) ⊔ (Ideal.span {x}).restrictScalars L) :
    Module.Finite L (A ⧸ Ideal.span {x}) ∧ Module.finrank L (A ⧸ Ideal.span {x}) ≤ a := by
  classical
  set q := (Ideal.Quotient.mkₐ L (Ideal.span {x})).toLinearMap
  have htop : Submodule.span L (Set.range (q ∘ z)) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨s, hs, i, hi, rfl⟩ := Submodule.mem_sup.1 (h w)
    rw [Set.range_comp, ← Submodule.map_span]
    refine ⟨s, hs, ?_⟩
    rw [Submodule.restrictScalars_mem] at hi
    simp [q, Ideal.Quotient.eq_zero_iff_mem.2 hi]
  refine ⟨⟨⟨Finset.univ.image (q ∘ z), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩⟩, ?_⟩
  have hle := finrank_range_le_card (R := L) (q ∘ z)
  rwa [Set.finrank, htop, finrank_top, Fintype.card_fin] at hle

variable {g : ℕ}

theorem v838051 (hE : w715122) (C : w569116 L g) (hC : C.v225906) (x : C.ring) (hx : x ≠ 0) :
    Module.Finite L (C.ring ⧸ Ideal.span {x}) ∧
      Module.finrank L (C.ring ⧸ Ideal.span {x}) ≤ (-x.1.order).toNat := by
  classical
  obtain ⟨w472461, w328243, -⟩ := (hE L g C.ring).2 C hC rfl
  set a := (-x.1.order).toNat with w112074
  have hx1 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  have hxa : x.1.order = -(a : ℤ) := by have := w472461 x.1 x.2; omega
  rcases Nat.eq_zero_or_pos a with ha0 | w702062
  · refine w845194 x (fun _ => 0) fun w => Submodule.mem_sup_right ?_
    rw [Submodule.restrictScalars_mem]
    set c := x.1.coeff 0
    have hc : c ≠ 0 := by
      have := HahnSeries.coeff_order_eq_zero.not.2 hx1
      rwa [hxa, ha0, Nat.cast_zero, neg_zero] at this
    have hd : x - algebraMap L C.ring c = 0 := by
      by_contra hd
      have w110546 : (x - algebraMap L C.ring c).1 ≠ 0 := fun h => hd (Subtype.ext h)
      have hcoe : (x - algebraMap L C.ring c).1 = x.1 - HahnSeries.single 0 c := by
        rw [← w752861]; rfl
      have w579418 : ∀ n ≤ (0 : ℤ), (x - algebraMap L C.ring c).1.coeff n = 0 := by
        intro n hn
        rw [hcoe, HahnSeries.coeff_sub, HahnSeries.coeff_single]
        rcases hn.lt_or_eq with hlt | rfl
        · rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [hxa, ha0]; simpa using hlt)]; simp [hlt.ne]
        · simp [c]
      exact (HahnSeries.coeff_order_eq_zero.not.2 w110546) (w579418 _ (w472461 _ (x - algebraMap L C.ring c).2))
    rw [sub_eq_zero.1 hd, Ideal.span_singleton_eq_top.2 ((Ne.isUnit hc).map (algebraMap L C.ring))]
    exact Submodule.mem_top
  have hG : {k : ℕ | ∀ f ∈ C.ring, f.order ≠ -(k : ℤ)}.Finite := Set.finite_of_encard_eq_coe w328243
  obtain ⟨B, hB⟩ := hG.bddAbove
  have hex : ∀ r : Fin a, ∃ m, m % a = r ∧ ∃ f ∈ C.ring, f ≠ 0 ∧ f.order = -(m : ℤ) := by
    intro r
    refine ⟨r + a * (B + 1), by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2], ?_⟩
    have hab : B + 1 ≤ a * (B + 1) := Nat.le_mul_of_pos_left _ w702062
    generalize a * (B + 1) = M at hab ⊢
    have hnot : ¬ ∀ f ∈ C.ring, f.order ≠ -(((r : ℕ) + M : ℕ) : ℤ) := fun h => by
      have := hB (show (r : ℕ) + M ∈ {k : ℕ | ∀ f ∈ C.ring, f.order ≠ -(k : ℤ)} from h); omega
    push Not at hnot
    obtain ⟨f, hf, hfo⟩ := hnot
    refine ⟨f, hf, fun h0 => ?_, hfo⟩
    rw [h0, HahnSeries.order_zero] at hfo
    omega
  let n : Fin a → ℕ := fun r => Nat.find (hex r)
  have hn : ∀ r : Fin a, n r % a = r ∧ ∃ f ∈ C.ring, f ≠ 0 ∧ f.order = -(n r : ℤ) := fun r => Nat.find_spec (hex r)
  have w159613 : ∀ (r : Fin a) (m : ℕ), m % a = r → (∃ f ∈ C.ring, f ≠ 0 ∧ f.order = -(m : ℤ)) → n r ≤ m :=
    fun r m h1 h2 => Nat.find_min' (hex r) ⟨h1, h2⟩
  choose f hfA w029106 hfo using fun r => (hn r).2
  let z : Fin a → C.ring := fun r => ⟨f r, hfA r⟩
  refine w845194 x z ?_
  set V := Submodule.span L (Set.range z) ⊔ (Ideal.span {x}).restrictScalars L
  have key : ∀ p : ℕ, ∀ w : C.ring, w.1 ≠ 0 → w.1.order = -(p : ℤ) → w ∈ V := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
    intro w hw0 hwo
    set r : Fin a := ⟨p % a, Nat.mod_lt _ w702062⟩
    have hnr : n r ≤ p := w159613 r p rfl ⟨w.1, w.2, hw0, hwo⟩
    obtain ⟨k, hk⟩ : a ∣ p - n r := (Nat.modEq_iff_dvd' hnr).1 (hn r).1
    have hp : p = n r + a * k := by rw [← hk]; omega
    set w' : C.ring := x ^ k * z r
    have w098949 : w'.1 = x.1 ^ k * f r := rfl
    have w528890 : w'.1 ≠ 0 := by rw [w098949]; exact mul_ne_zero (pow_ne_zero k hx1) (w029106 r)
    have w435071 : w'.1.order = -(p : ℤ) := by
      rw [w098949, HahnSeries.order_mul (pow_ne_zero k hx1) (w029106 r), HahnSeries.order_pow, hxa, hfo r, hp,
        nsmul_eq_mul]
      push_cast; ring
    have w228159 : w' ∈ V := by
      rcases k with _ | k
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨r, by simp [w']⟩)
      · refine Submodule.mem_sup_right ?_
        rw [Submodule.restrictScalars_mem]
        exact Ideal.mul_mem_right _ _
          (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self x) _ (Nat.succ_pos k))
    set c := w.1.coeff w.1.order / w'.1.coeff w'.1.order
    set e : C.ring := algebraMap L C.ring c * w'
    have hcoe : (w - e).1 = w.1 - c • w'.1 := by rw [w075639]; rfl
    have w554030 : w = (w - e) + e := by abel
    rw [w554030]
    refine V.add_mem ?_ (by rw [show e = c • w' from (Algebra.smul_def c w').symm]; exact V.smul_mem c w228159)
    by_cases hz : (w - e).1 = 0
    · rw [show w - e = 0 from Subtype.ext hz]; exact V.zero_mem
    have hlt : w.1.order < (w - e).1.order := by
      rcases w236355 w528890 (hwo.trans w435071.symm) with h0 | hlt
      · exact absurd (hcoe.trans h0) hz
      · rwa [hcoe]
    have hle := w472461 _ (w - e).2
    rw [hwo] at hlt
    exact ih (-(w - e).1.order).toNat (by omega) _ hz (by omega)
  intro w
  by_cases hw : w.1 = 0
  · rw [show w = 0 from Subtype.ext hw]; exact V.zero_mem
  · have := w472461 w.1 w.2
    exact key (-w.1.order).toNat w hw (by omega)

theorem w256260 (hE : w715122) (C : w569116 L g) (hC : C.v225906) : ¬ IsField C.ring := by
  intro hF
  have w472461 := ((hE L g C.ring).2 C hC rfl).1
  have hng : 2 * g + 1 ∉ C.w658876 := fun h => by have := (hC.range _ h).2; omega
  set y : C.ring := ⟨C.f (2 * g + 1), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have hy1 : y.1.coeff (-((2 * g + 1 : ℕ) : ℤ)) = 1 := by
    rw [show y.1 = C.f (2 * g + 1) from rfl, hC.w730648 _ hng _ hng]; simp
  have hy0 : y ≠ 0 := fun h => by
    rw [show y.1 = 0 from congrArg Subtype.val h, HahnSeries.coeff_zero] at hy1; exact zero_ne_one hy1
  obtain ⟨w, hw⟩ := hF.mul_inv_cancel hy0
  have hw1 : y.1 * w.1 = 1 := congrArg Subtype.val hw
  have hw0 : w.1 ≠ 0 := fun h => by rw [h, mul_zero] at hw1; exact zero_ne_one hw1
  have w694920 : y.1 ≠ 0 := fun h => by rw [h, zero_mul] at hw1; exact zero_ne_one hw1
  have hsum := HahnSeries.order_mul w694920 hw0
  rw [hw1, HahnSeries.order_one] at hsum
  have h1 := HahnSeries.order_le_of_coeff_ne_zero (hy1.symm ▸ one_ne_zero : y.1.coeff _ ≠ 0)
  have h2 := w472461 w.1 w.2
  push_cast at h1
  omega

theorem w926176 (hB : w589792) (C : w569116 L g) (hC : C.v225906) (χ : C.ring →ₐ[L] L) :
    ∃ x ∈ RingHom.ker χ, x ≠ 0 ∧ x.1.order = -((2 * g + 1 : ℕ) : ℤ) := by
  have w295639 : w371391 (2 * g + 1) (C.f (2 * g + 1)) := (hB L g C hC).2.1 _ (by omega)
  set y : C.ring := ⟨C.f (2 * g + 1), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  set x : C.ring := y - algebraMap L C.ring (χ y)
  have hcoeff : ∀ m : ℤ, x.1.coeff m = (C.f (2 * g + 1)).coeff m - (if m = 0 then χ y else 0) := by
    intro m
    show (C.f (2 * g + 1) - algebraMap L L⸨X⸩ (χ y)).coeff m = _
    by_cases hm : m = 0 <;> simp [hm, w752861]
  have w713276 : -((2 * g + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have h1 : x.1.coeff (-((2 * g + 1 : ℕ) : ℤ)) = 1 := by
    rw [hcoeff, w295639.1]; simp only [w713276, ↓reduceIte, sub_zero]
  have w800715 : ∀ m < -((2 * g + 1 : ℕ) : ℤ), x.1.coeff m = 0 := fun m hm => by
    have hm0 : m ≠ 0 := by omega
    rw [hcoeff, w295639.2 m hm]; simp only [hm0, ↓reduceIte, sub_zero]
  have hx0 : x.1 ≠ 0 := fun h => by rw [h, HahnSeries.coeff_zero] at h1; exact zero_ne_one h1
  refine ⟨x, ?_, fun h => hx0 (by rw [h]; rfl), ?_⟩
  · rw [RingHom.mem_ker]
    simp [x]
  · refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)) ?_
    by_contra hlt
    push Not at hlt
    exact (HahnSeries.coeff_order_eq_zero.not.2 hx0) (w800715 _ hlt)

end w439130.w705092.w541206.v476208.w438592.v911848.w024529
