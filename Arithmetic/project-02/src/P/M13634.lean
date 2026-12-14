import P.M83913
import P.M81413
import P.M61021

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.w846084

open w569116

def w046440 {A : Type} [CommRing A] (p : ℕ) (x : A⸨X⸩) : Prop := ∀ n < -(p : ℤ), x.coeff n = 0

section w875754

variable {A : Type} [CommRing A] {p q : ℕ} {x y : A⸨X⸩}

theorem w046440.mono (h : w046440 p x) (hpq : p ≤ q) : w046440 q x :=
  fun n hn => h n (by omega)

theorem w046440.add (hx : w046440 p x) (hy : w046440 p y) : w046440 p (x + y) :=
  fun n hn => by rw [HahnSeries.coeff_add, hx n hn, hy n hn, add_zero]

theorem w046440.v121055 (hx : w046440 p x) (hy : w046440 p y) : w046440 p (x - y) :=
  fun n hn => by rw [HahnSeries.coeff_sub, hx n hn, hy n hn, sub_zero]

theorem w046440.v078602 {α : Type} (s : Finset α) (f : α → A⸨X⸩) (h : ∀ i ∈ s, w046440 p (f i)) :
    w046440 p (∑ i ∈ s, f i) :=
  fun n hn => by rw [HahnSeries.coeff_sum]; exact Finset.sum_eq_zero fun i hi => h i hi n hn

theorem w046440.mul (hx : w046440 p x) (hy : w046440 q y) : w046440 (p + q) (x * y) := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun w842588 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : w842588.1 < -(p : ℤ)
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by push_cast at hn; omega), mul_zero]

theorem w271419 (x : A⸨X⸩) : ∃ p, w046440 p x :=
  ⟨(-x.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem w046440.map {B : Type} [CommRing B] (ρ : A →+* B) (h : w046440 p x) : w046440 p (x.map ρ) :=
  fun n hn => by rw [HahnSeries.map_coeff, h n hn, map_zero]

theorem w689521 [Nontrivial A] {m : ℕ} {E : A⸨X⸩} (hE : w371391 m E)
    (h : w046440 (m + q) (E * y)) : w046440 q y := by
  intro n hn
  by_contra w713276
  have hy0 : y ≠ 0 := fun h0 => w713276 (by rw [h0, HahnSeries.coeff_zero])
  have w076856 : E ≠ 0 := fun h0 => by
    have := hE.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact zero_ne_one this
  have w800681 : E.order = -(m : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hE.1]; exact one_ne_zero)) ?_
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr w076856) (hE.2 _ (lt_of_not_ge hlt))
  have hlead : E.leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, w800681, hE.1]
  have w573898 : y.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero w713276
  have key := HahnSeries.coeff_mul_order_add_order E y
  rw [hlead, one_mul, h _ (by rw [w800681]; push_cast; omega)] at key
  exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 key.symm

end w875754

section w569116

variable {A : Type} [CommRing A] {g : ℕ} {C : w569116 A g}

theorem w172177 (hC : C.v225906) (k : ℕ) : w046440 (max k (2 * g)) (C.f k) := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [w882896.w118323 hC (w882896.w085664 hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem w638215 (hC : C.v225906) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : w046440 p x) :
    x = ∑ l ∈ Finset.range (p + 1), x.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [(w882896.w761177 hC x).1 hx]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  rw [Function.mem_support] at hl
  exact hl (by rw [hp _ (by omega), zero_smul])

theorem w986741 (hC : C.v225906) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : w046440 p x)
    (h0 : ∀ l ≤ p, l ∉ C.w658876 → x.coeff (-(l : ℤ)) = 0) : x = 0 := by
  rw [w638215 hC hx hp]
  refine Finset.sum_eq_zero fun l hl => ?_
  by_cases hg : l ∈ C.w658876
  · rw [hC.zero l hg, smul_zero]
  · rw [h0 l (by simp at hl; omega) hg, zero_smul]

theorem w430318 (hC : C.v225906) {m : ℕ} {E : A⸨X⸩} (hE : E ∈ C.ring) (hm : w371391 m E)
    {h : A⸨X⸩} (hh : h ∈ C.ring) : ∃ q ∈ C.ring, w046440 (m + 2 * g) (h - E * q) := by
  obtain ⟨p, hp⟩ := w271419 h
  induction p generalizing h with
  | zero => exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono (Nat.zero_le _)⟩
  | succ p ih =>
    by_cases hle : p + 1 ≤ m + 2 * g
    · exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono hle⟩
    set j := p + 1 - m
    have w754727 : w371391 (p + 1) (E * C.f j) := by
      have := w882896.w558704 hm (w882896.w887295 hC (j := j) (by omega))
      rwa [show m + j = p + 1 by omega] at this
    set c := h.coeff (-((p + 1 : ℕ) : ℤ))
    have hmem : h - c • (E * C.f j) ∈ C.ring :=
      C.ring.sub_mem hh (w806388 C.ring c (C.ring.mul_mem hE (Algebra.subset_adjoin ⟨j, rfl⟩)))
    have w937357 : w046440 p (h - c • (E * C.f j)) := by
      intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases lt_or_eq_of_le (show n ≤ -((p + 1 : ℕ) : ℤ) by push_cast; omega) with hlt | heq
      · rw [hp n hlt, w754727.2 n hlt, mul_zero, sub_zero]
      · rw [heq, w754727.1, mul_one, sub_self]
    obtain ⟨q, hq, hq'⟩ := ih hmem w937357
    refine ⟨q + c • C.f j, C.ring.add_mem hq (w806388 C.ring c (Algebra.subset_adjoin ⟨j, rfl⟩)), ?_⟩
    have : h - E * (q + c • C.f j) = h - c • (E * C.f j) - E * q := by
      rw [w075639, w075639]; ring
    rw [this]; exact hq'

end w569116


section LinearAlgebra

theorem w198212 {K J σ : Type} [Field K] [Fintype J] [DecidableEq J] [Finite σ]
    (v : σ → J → K) :
    Submodule.span K (Set.range v) = ⊤ ↔ ∃ e : J → σ, (Matrix.of fun i j => v (e j) i).det ≠ 0 := by
  constructor
  · intro htop
    obtain ⟨κ, a, ha, w477261, hli⟩ := exists_linearIndependent' K v
    have : Finite κ := Finite.of_injective a ha
    let _ : Fintype κ := Fintype.ofFinite κ
    rw [htop] at w477261
    let b := Module.Basis.mk hli w477261.ge
    have hcard : Fintype.card J = Fintype.card κ := by
      rw [← Module.finrank_fintype_fun_eq_card K, Module.finrank_eq_card_basis b]
    let eqv := Fintype.equivOfCardEq hcard
    refine ⟨a ∘ eqv, ?_⟩
    have w382661 : LinearIndependent K (Matrix.of fun i j => v ((a ∘ eqv) j) i).col := by
      have : (Matrix.of fun i j => v ((a ∘ eqv) j) i).col = (v ∘ a) ∘ eqv := by
        funext j i; simp [Matrix.col_apply]
      rw [this]; exact hli.comp eqv eqv.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp w382661)).ne_zero
  · rintro ⟨e, he⟩
    have hli : LinearIndependent K (v ∘ e) := by
      have h := Matrix.linearIndependent_cols_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he))
      have : (Matrix.of fun i j => v (e j) i).col = v ∘ e := by funext j i; simp [Matrix.col_apply]
      rwa [this] at h
    have htop := hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_fintype_fun_eq_card])
    exact eq_top_iff.mpr (htop ▸ Submodule.span_mono (Set.range_comp_subset_range e v))

end LinearAlgebra

section Products

variable {A : Type} [CommRing A] {ι : Type}

def w993968 (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι) (a b : ℕ) : Fin (a + 1) ⊕ (ι × Fin (b + 1)) → A⸨X⸩ :=
  Sum.elim (fun j => D l₀ * f j) fun p => D p.1 * f p.2

def v812463 (S : Finset ℕ) (P : ℕ) (x : A⸨X⸩) : {i : Fin (P + 1) // (i : ℕ) ∉ S} → A :=
  fun i => x.coeff (-((i : ℕ) : ℤ))

theorem w397284 {B : Type} [CommRing B] (ρ : A →+* B) (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι)
    (a b : ℕ) (s : Fin (a + 1) ⊕ (ι × Fin (b + 1))) :
    (w993968 D f l₀ a b s).map ρ = w993968 (fun l => (D l).map ρ) (fun j => (f j).map ρ) l₀ a b s := by
  rcases s with j | ⟨l, k⟩ <;> exact map_mul (BaseChange.v938832 ρ) _ _

def w114795 (K : Type) [Field K] (S : Finset ℕ) (P : ℕ) :
    K⸨X⸩ →ₗ[K] ({i : Fin (P + 1) // (i : ℕ) ∉ S} → K) where
  toFun := v812463 S P
  map_add' x y := by funext i; simp [v812463]
  map_smul' c x := by funext i; simp [v812463]

end Products

theorem w472209 {K : Type} [Field K] {g : ℕ} {C : w569116 K g} (hC : C.v225906) {ι : Type}
    [Fintype ι] (D : ι → K⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m d : ℕ} (hm : w371391 m (D l₀))
    (hd : ∀ l, w046440 d (D l)) :
    Submodule.span K (Set.range fun s =>
      v812463 C.w658876 (m + (d + (m + 2 * g))) (w993968 D C.f l₀ (d + (m + 2 * g)) (m + 2 * g) s)) = ⊤ ↔
    Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) = ⊤ := by
  classical
  set w702044 := m + 2 * g with w594884
  set w513889 := d + w702044 with w053404
  set P := m + w513889 with hP
  have w835404 : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have w104338 : ∀ s, w993968 D C.f l₀ w513889 w702044 s ∈ C.ring := by
    rintro (j | ⟨l, k⟩)
    · exact C.ring.mul_mem (hD l₀) (w835404 _)
    · exact C.ring.mul_mem (hD l) (w835404 _)
  have w508251 : ∀ s, w046440 P (w993968 D C.f l₀ w513889 w702044 s) := by
    rintro (j | ⟨l, k⟩)
    · refine ((show w046440 m (D l₀) from hm.2).mul (w172177 hC j)).mono ?_
      have := j.2
      have : max (j : ℕ) (2 * g) ≤ w513889 := max_le (by omega) (by omega)
      omega
    · refine ((hd l).mul (w172177 hC k)).mono ?_
      have := k.2
      have : max (k : ℕ) (2 * g) ≤ w702044 := max_le (by omega) (by omega)
      omega
  constructor
  · intro htop
    have h1 : w114795 K C.w658876 P 1 ∈ Submodule.span K
        (Set.range fun s => v812463 C.w658876 P (w993968 D C.f l₀ w513889 w702044 s)) := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    have hy0 : (1 : K⸨X⸩) - ∑ s, a s • w993968 D C.f l₀ w513889 w702044 s = 0 := by
      refine w986741 hC (p := P) ?_ ?_ ?_
      · exact C.ring.sub_mem C.ring.one_mem
          (C.ring.sum_mem fun s _ => w806388 C.ring _ (w104338 s))
      · refine w046440.v121055 (fun n hn => ?_) (w046440.v078602 _ _ fun s _ n hn => ?_)
        · have h : n ≠ 0 := by omega
          simp [HahnSeries.coeff_one, h]
        · rw [HahnSeries.coeff_smul, w508251 s n hn, smul_zero]
      · intro l hl hg
        have := congrFun ha ⟨⟨l, by omega⟩, hg⟩
        simp only [Finset.sum_apply, Pi.smul_apply, w114795, LinearMap.coe_mk, AddHom.coe_mk, v812463,
          smul_eq_mul] at this
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
        simp only [HahnSeries.coeff_smul, smul_eq_mul]
        rw [this, sub_self]
    have w313712 : (1 : C.ring) = ∑ s, algebraMap K C.ring (a s) * ⟨_, w104338 s⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_one, AddSubmonoidClass.coe_finsetSum]
      refine (sub_eq_zero.mp hy0).trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, w075639]
    rw [Ideal.eq_top_iff_one, w313712]
    refine Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ ?_
    rcases s with j | ⟨l, k⟩
    · have : (⟨w993968 D C.f l₀ w513889 w702044 (Sum.inl j), w104338 _⟩ : C.ring) =
          ⟨D l₀, hD l₀⟩ * ⟨C.f j, w835404 j⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l₀, rfl⟩)
    · have : (⟨w993968 D C.f l₀ w513889 w702044 (Sum.inr (l, k)), w104338 _⟩ : C.ring) =
          ⟨D l, hD l⟩ * ⟨C.f k, w835404 k⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
  · intro htop
    have w477261 : ∀ x ∈ C.ring, w046440 P x →
        x ∈ Submodule.span K (Set.range (w993968 D C.f l₀ w513889 w702044)) := by
      intro x hx hxp
      have hxI : (⟨x, hx⟩ : C.ring) ∈ Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) :=
        by rw [htop]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hxI
      have hc' : x = ∑ l, (c l : K⸨X⸩) * D l := by
        have := congrArg Subtype.val hc
        rw [AddSubmonoidClass.coe_finsetSum] at this
        exact this.symm
      choose q hq hqp using fun l => w430318 hC (hD l₀) hm (c l).2
      set Q := ∑ l, q l * D l with w880091
      have w964064 : x = D l₀ * Q + ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
        rw [hc', w880091, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      have w465604 : ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l ∈
          Submodule.span K (Set.range (w993968 D C.f l₀ w513889 w702044)) := by
        refine Submodule.sum_mem _ fun l _ => ?_
        have hr := w638215 hC (C.ring.sub_mem (c l).2 (C.ring.mul_mem (hD l₀) (hq l))) (hqp l)
        rw [hr, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Submodule.sum_mem _ fun k _ => ?_
        have : ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • C.f k * D l =
            ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • w993968 D C.f l₀ w513889 w702044 (Sum.inr (l, k)) := by
          simp only [w993968, Sum.elim_inr]
          rw [w075639, w075639]; ring
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      have w961790 : w046440 (d + w702044) (∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l) :=
        w046440.v078602 _ _ fun l _ => ((hqp l).mul (hd l)).mono (by omega)
      have w996371 : Q ∈ C.ring := C.ring.sum_mem fun l _ => C.ring.mul_mem (hq l) (hD l)
      have w865552 : w046440 w513889 Q := by
        refine w689521 hm ?_
        have : D l₀ * Q = x - ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
          rw [w964064]; ring
        rw [this]
        exact hxp.v121055 (w961790.mono (by omega))
      rw [w964064]
      refine Submodule.add_mem _ ?_ w465604
      rw [w638215 hC w996371 w865552, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Submodule.sum_mem _ fun j _ => ?_
      have : D l₀ * (Q.coeff (-((j : ℕ) : ℤ)) • C.f j) =
          Q.coeff (-((j : ℕ) : ℤ)) • w993968 D C.f l₀ w513889 w702044 (Sum.inl j) := by
        simp only [w993968, Sum.elim_inl]
        rw [w075639, w075639]; ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [eq_top_iff, ← (Pi.basisFun K _).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hfi := Submodule.apply_mem_span_image_of_mem_span (w114795 K C.w658876 P)
      (w477261 (C.f i) (w835404 _) ((w172177 hC i).mono (max_le (by have := i.1.2; omega) (by omega))))
    rw [← Set.range_comp] at hfi
    have w734129 : w114795 K C.w658876 P (C.f i) = Pi.basisFun K _ i := by
      funext i'
      simp only [Pi.basisFun_apply, w114795, LinearMap.coe_mk, AddHom.coe_mk, v812463]
      rw [w882896.w118323 hC i'.2, Pi.single_apply]
      congr 1
      exact propext ⟨fun h => Subtype.ext (Fin.ext h), fun h => by rw [h]⟩
    rw [← w734129]
    exact hfi

theorem w554209 {R : Type} [CommRing R] {g : ℕ} {C : w569116 R g} (hC : C.v225906) {ι : Type}
    [Fintype ι] (D : ι → R⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m : ℕ} (hm : w371391 m (D l₀)) :
    ∃ (r : ℕ) (δ : Fin r → R), ∀ (L : Type) [Field L] (ρ : R →+* L), (∃ k, ρ (δ k) ≠ 0) ↔
      Ideal.span (Set.range fun l =>
        (⟨(D l).map ρ, BaseChange.w843667 ρ (hD l)⟩ : (C.map ρ).ring)) = ⊤ := by
  classical
  choose p hp using fun l => w271419 (D l)
  set d := ∑ l, p l
  have hd : ∀ l, w046440 d (D l) := fun l =>
    (hp l).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  set w702044 := m + 2 * g
  set w513889 := d + w702044
  set P := m + w513889
  let M : ({i : Fin (P + 1) // (i : ℕ) ∉ C.w658876} → Fin (w513889 + 1) ⊕ (ι × Fin (w702044 + 1))) →
      Matrix {i : Fin (P + 1) // (i : ℕ) ∉ C.w658876} {i : Fin (P + 1) // (i : ℕ) ∉ C.w658876} R :=
    fun e => Matrix.of fun i j => v812463 C.w658876 P (w993968 D C.f l₀ w513889 w702044 (e j)) i
  refine ⟨Fintype.card _, fun k => (M ((Fintype.equivFin _).symm k)).det, fun L _ ρ => ?_⟩
  have w874352 : w371391 m ((D l₀).map ρ) :=
    ⟨by rw [HahnSeries.map_coeff, hm.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hm.2 n hn, map_zero]⟩
  rw [← w472209 (BaseChange.w121456 ρ hC) (fun l => (D l).map ρ) _ l₀ w874352
    (fun l => (hd l).map ρ)]
  change (∃ k, _) ↔ Submodule.span L (Set.range fun s => v812463 C.w658876 P
    (w993968 (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ w513889 w702044 s)) = ⊤
  rw [w198212]
  have key : ∀ e, ρ (M e).det = (Matrix.of fun i j => v812463 C.w658876 P
      (w993968 (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ w513889 w702044 (e j)) i).det := by
    intro e
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, v812463]
    rw [← HahnSeries.map_coeff, w397284]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, (key _) ▸ hk⟩
  · rintro ⟨e, he⟩
    refine ⟨Fintype.equivFin _ e, ?_⟩
    show ρ (M ((Fintype.equivFin _).symm (Fintype.equivFin _ e))).det ≠ 0
    rw [Equiv.symm_apply_apply, key]
    exact he

end w439130.w705092.w541206.w846084
