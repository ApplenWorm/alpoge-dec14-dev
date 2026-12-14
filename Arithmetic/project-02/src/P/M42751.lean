import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

omit [w030724 k F] in
private theorem w712024 (P : w877358 k F) (z f : F) {i : ℤ} (hi : i < P.v121985 f) :
    (P.v891008 z f).coeff i = 0 := by
  unfold w877358.v891008
  split_ifs with h
  · show P.v010477 z i f = 0
    unfold w877358.v010477
    rw [ite_eq_left_iff.mpr fun h => absurd hi h]
  · simp

private theorem w551964 (hM : w458836) (P : w877358 k F) (z : F)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.v891008 z f) {u : F} (hu : u ≠ 0)
    (h0 : P.v121985 u = 0) : (φ u).coeff 0 ≠ 0 := by
  have hnn : ∀ v : F, P.v121985 v = 0 → φ v ≠ 0 → 0 ≤ (φ v).order := by
    intro v w573381 w713276
    by_contra hlt
    push Not at hlt
    have := (HahnSeries.coeff_order_eq_zero.not).mpr w713276
    rw [hφ] at this hlt
    rw [w712024 P z v (by rw [w573381]; exact hlt)] at this
    exact this rfl
  have w728137 : φ u * φ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have hA : φ u ≠ 0 := fun h => by rw [h, zero_mul] at w728137; exact zero_ne_one w728137
  have hB : φ u⁻¹ ≠ 0 := fun h => by rw [h, mul_zero] at w728137; exact zero_ne_one w728137
  intro hc
  have h1 : (φ u).order ≠ 0 := fun h => (HahnSeries.coeff_order_eq_zero.not).mpr hA (by rw [h]; exact hc)
  have h2 := hnn u h0 hA
  have h3 := hnn u⁻¹ (by rw [P.w926864 hM hu, h0, neg_zero]) hB
  have h4 := HahnSeries.order_mul hA hB
  rw [w728137, HahnSeries.order_one] at h4
  omega

private theorem w749147 (hM : w458836) (hA : w290944) (hC : w620385)
    (hH : w503973) (hP : w478370) (P : w877358 k F) {f : F} (hf : P.v494659 0 f) :
    ∃ c : k, P.v494659 1 (f - algebraMap k F c) := by
  obtain ⟨φ, hφ, -⟩ := hH k F P P.v901826 (P.w768506 hP)
  refine ⟨(φ f).coeff 0, ?_⟩
  by_cases hg0 : f - algebraMap k F ((φ f).coeff 0) = 0
  · exact Or.inl hg0
  have hpos : 0 ≤ P.v121985 (f - algebraMap k F ((φ f).coeff 0)) :=
    (P.w305260 hM hA hf (P.w133803 hC _)).resolve_left hg0
  refine Or.inr ?_
  by_contra hlt
  apply w551964 hM P P.v901826 φ hφ hg0 (by omega)
  rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply]
  simp

private theorem w231333 (w512847 : w660009) (a : F) :
    {P : w877358 k F | ¬ P.v494659 0 a}.Finite := by
  by_cases ha : a = 0
  · simp [w877358.v494659, ha]
  · refine (w512847 k F a ha).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, w877358.v494659, not_or, not_le] at hP ⊢
    omega

private def w882759 (hM : w458836) (P : w877358 k F) (B : Subalgebra k F) : Subalgebra k F where
  carrier := {f | ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.v121985 h = 0 ∧ f = g / h}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', w918091, ho', rfl⟩
    exact ⟨g * g', B.mul_mem hg hg', h * h', B.mul_mem hh hh', mul_ne_zero h0 w918091,
      by rw [hM k F P h h' h0 w918091, ho, ho', add_zero], by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', w918091, ho', rfl⟩
    exact ⟨g * h' + h * g', B.add_mem (B.mul_mem hg hh') (B.mul_mem hh hg'), h * h',
      B.mul_mem hh hh', mul_ne_zero h0 w918091, by rw [hM k F P h h' h0 w918091, ho, ho', add_zero],
      by rw [div_add_div _ _ h0 w918091]⟩
  algebraMap_mem' c := ⟨algebraMap k F c, B.algebraMap_mem c, 1, B.one_mem, one_ne_zero,
    P.v976526 hM, by rw [div_one]⟩

private theorem w129065 {hM : w458836} {P : w877358 k F} {B : Subalgebra k F} {f : F} :
    f ∈ w882759 hM P B ↔ ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.v121985 h = 0 ∧ f = g / h := Iff.rfl

private def w577343 (L : Subalgebra k F) (s f : F) : Prop :=
  ∃ κ : k, ∃ f₁ ∈ L, f = algebraMap k F κ + s * f₁

omit [w030724 k F] in
private theorem w577343.const (L : Subalgebra k F) (s : F) (κ : k) :
    w577343 L s (algebraMap k F κ) :=
  ⟨κ, 0, L.zero_mem, by rw [mul_zero, add_zero]⟩

omit [w030724 k F] in
private theorem w577343.add {L : Subalgebra k F} {s f g : F} (hf : w577343 L s f)
    (hg : w577343 L s g) : w577343 L s (f + g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  exact ⟨κ + ι, f₁ + g₁, L.add_mem hf₁ hg₁, by rw [map_add]; ring⟩

omit [w030724 k F] in
private theorem w577343.mul {L : Subalgebra k F} {s f g : F} (hs : s ∈ L) (hf : w577343 L s f)
    (hg : w577343 L s g) : w577343 L s (f * g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  refine ⟨κ * ι, algebraMap k F κ * g₁ + algebraMap k F ι * f₁ + s * f₁ * g₁, ?_,
    by rw [map_mul]; ring⟩
  exact L.add_mem (L.add_mem (L.mul_mem (L.algebraMap_mem κ) hg₁)
    (L.mul_mem (L.algebraMap_mem ι) hf₁)) (L.mul_mem (L.mul_mem hs hf₁) hg₁)

private theorem w086466 (hM : w458836) (hA : w290944) (hC : w620385)
    (P : w877358 k F) {x y s : F} {c b : k} (hx : P.v494659 0 x) (hy : P.v494659 0 y)
    (hsx : x = algebraMap k F c + s) (hs1 : P.v494659 1 s) (hs0 : s ≠ 0)
    (hyb : P.v494659 1 (y - algebraMap k F b)) (p : F[X])
    (hp : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ P.v121985 h = 0 ∧ p.coeff n = g / h)
    (hpy : p.eval y = 0) (w579870 : (derivative p).eval y ≠ 0)
    (hd : P.v121985 ((derivative p).eval y) = 0) {f : F} (hf : f ∈ Algebra.adjoin k ({x, y} : Set F))
    (w029106 : f ≠ 0) : P.v121985 s ∣ P.v121985 f := by
  set B := Algebra.adjoin k ({x, y} : Set F) with hB
  set L := w882759 hM P B with hL
  have hxB : x ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have w310462 : y ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hXB : Algebra.adjoin k ({x} : Set F) ≤ B :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have w885552 : ∀ g ∈ B, P.v494659 0 g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hx
      · rw [Set.mem_singleton_iff.mp h]; exact hy
    | algebraMap r => exact P.w133803 hC r
    | add a b _ _ ha hb => exact hA k F P 0 a b ha hb
    | mul a b _ _ ha hb => simpa using P.w058150 hM ha hb
  have w646408 : ∀ g ∈ L, P.v494659 0 g := by
    intro g hg
    obtain ⟨g', hg', h, _, h0, ho, rfl⟩ := w129065.mp hg
    by_cases hg0 : g' = 0
    · exact Or.inl (by rw [hg0, zero_div])
    · exact Or.inr (by rw [P.w620740 hM hg0 h0, ho, sub_zero]; exact (w885552 g' hg').resolve_left hg0)
  have w482950 : ∀ g ∈ B, g ∈ L := fun g hg =>
    w129065.mpr ⟨g, hg, 1, B.one_mem, one_ne_zero, P.v976526 hM, (div_one g).symm⟩
  have hinv : ∀ g ∈ L, g ≠ 0 → P.v121985 g = 0 → g⁻¹ ∈ L := by
    intro g hg hg0 w815993
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := w129065.mp hg
    have w229887 : g' ≠ 0 := by rintro rfl; simp at hg0
    refine w129065.mpr ⟨h, hh, g', hg', w229887, ?_, by rw [inv_div]⟩
    rw [P.w620740 hM w229887 h0, ho, sub_zero] at w815993
    exact w815993
  have hsL : s ∈ L := w482950 s (by
    rw [show s = x - algebraMap k F c by rw [hsx]; ring]
    exact B.sub_mem hxB (B.algebraMap_mem c))
  have w762077 : ∀ g h, w577343 L s g → w577343 L s h → h ∈ L → h ≠ 0 → P.v121985 h = 0 →
      w577343 L s (g / h) := by
    rintro _ _ ⟨γ, g₁, hg₁, rfl⟩ ⟨η, h₁, hh₁, rfl⟩ w017120 w767044 w094721
    have hη : η ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_add] at w767044 w094721
      rcases P.w058150 hM hs1 (w646408 h₁ hh₁) with h | h
      · exact w767044 h
      · omega
    have w998002 : algebraMap k F η ≠ 0 := (_root_.map_ne_zero _).mpr hη
    refine ⟨γ / η, algebraMap k F η⁻¹ * (algebraMap k F η * g₁ - algebraMap k F γ * h₁) *
      (algebraMap k F η + s * h₁)⁻¹, ?_, ?_⟩
    · exact L.mul_mem (L.mul_mem (L.algebraMap_mem _) (L.sub_mem (L.mul_mem
        (L.algebraMap_mem _) hg₁) (L.mul_mem (L.algebraMap_mem _) hh₁))) (hinv _ w017120 w767044 w094721)
    · rw [map_div₀, map_inv₀]
      field_simp
      ring
  have w098827 : ∀ g, w577343 L s g → P.v494659 1 g → ∃ g₁ ∈ L, g = s * g₁ := by
    rintro _ ⟨κ, g₁, hg₁, rfl⟩ hg
    have h1 : P.v494659 1 (algebraMap k F κ) := by
      have := P.w305260 hM hA hg (by simpa using P.w058150 hM hs1 (w646408 g₁ hg₁))
      simpa using this
    rw [P.w493646 hC h1, map_zero, zero_add]
    exact ⟨g₁, hg₁, rfl⟩
  have hxA : w577343 L s x := ⟨c, 1, L.one_mem, by rw [hsx, mul_one]⟩
  have hX : ∀ g ∈ Algebra.adjoin k ({x} : Set F), w577343 L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact hxA
    | algebraMap r => exact w577343.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have w916902 : ∀ n, p.coeff n ∈ L := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    exact w129065.mpr ⟨g, hXB hg, h, hXB hh, h0, ho, he⟩
  have w970366 : ∀ n, w577343 L s (p.coeff n) := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    rw [he]
    exact w762077 g h (hX g hg) (hX h hh) (w482950 h (hXB hh)) h0 ho
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L F) p).mpr fun n =>
      Set.mem_range.mpr ⟨⟨p.coeff n, w916902 n⟩, rfl⟩)
  have w036682 : ∀ (r : L[X]) (a : L), algebraMap L F (r.eval a) =
      (r.map (algebraMap L F)).eval (algebraMap L F a) := fun r a => by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  set w904413 : L := ⟨y, w482950 y w310462⟩
  set bL : L := algebraMap k L b
  set N := q /ₘ (X - C bL)
  have w157548 : q = C (q.eval bL) + (X - C bL) * N := by
    have := Polynomial.modByMonic_add_div q (X - C bL)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at this
    exact this.symm
  have w400209 : q.eval w904413 = q.eval bL + (w904413 - bL) * N.eval w904413 := by
    conv_lhs => rw [w157548]
    simp
  have w238992 : (derivative q).eval w904413 = N.eval w904413 + (w904413 - bL) * (derivative N).eval w904413 := by
    conv_lhs => rw [w157548]
    simp [derivative_mul]
  have w726112 : algebraMap L F w904413 = y := rfl
  have hbF : algebraMap L F bL = algebraMap k F b := rfl
  have w566506 : algebraMap L F (q.eval w904413) = 0 := by rw [w036682, hq, w726112, hpy]
  have w146431 : algebraMap L F ((derivative q).eval w904413) = (derivative p).eval y := by
    rw [w036682, ← Polynomial.derivative_map, hq, w726112]
  set r := algebraMap L F (q.eval bL) with hr
  set n₀ := algebraMap L F (N.eval w904413) with hn₀
  set n₁ := algebraMap L F ((derivative N).eval w904413) with hn₁
  have w566366 : n₀ ∈ L := (N.eval w904413).2
  have w688673 : n₁ ∈ L := ((derivative N).eval w904413).2
  have w203289 : 0 = r + (y - algebraMap k F b) * n₀ := by
    rw [← w566506, w400209, map_add, map_mul, map_sub, w726112, hbF]
  have w392273 : (derivative p).eval y = n₀ + (y - algebraMap k F b) * n₁ := by
    rw [← w146431, w238992, map_add, map_mul, map_sub, w726112, hbF]
  have w207605 : w577343 L s r := by
    have : r = p.eval (algebraMap k F b) := by rw [hr, w036682, hq, hbF]
    rw [this, Polynomial.eval_eq_sum_range]
    refine Finset.sum_induction _ (w577343 L s) (fun a b ha hb => ha.add hb)
      (by simpa using w577343.const L s 0) fun i _ => (w970366 i).mul hsL ?_
    rw [← map_pow]
    exact w577343.const L s _
  have w763200 : n₀ ≠ 0 ∧ P.v121985 n₀ = 0 := by
    by_contra hcon
    have h1 : P.v494659 1 n₀ := by
      rcases w646408 n₀ w566366 with h | h
      · exact Or.inl h
      · by_cases h0 : n₀ = 0
        · exact Or.inl h0
        · exact Or.inr (by have := not_and.mp hcon h0; omega)
    have h2 : P.v494659 1 ((derivative p).eval y) := by
      rw [w392273]
      exact hA k F P 1 _ _ h1 (by simpa using P.w058150 hM hyb (w646408 n₁ w688673))
    rcases h2 with h | h
    · exact w579870 h
    · omega
  have hr1 : P.v494659 1 r := by
    have : r = -((y - algebraMap k F b) * n₀) := by linear_combination -w203289
    rw [this]
    exact P.w621548 hM (by simpa using P.w058150 hM hyb (w646408 n₀ w566366))
  obtain ⟨w, w188908, hw⟩ := w098827 r w207605 hr1
  have hyA : w577343 L s y := by
    refine ⟨b, -(w * n₀⁻¹), L.neg_mem (L.mul_mem w188908 (hinv n₀ w566366 w763200.1 w763200.2)), ?_⟩
    have h1 : (y - algebraMap k F b) * n₀ = -(s * w) := by linear_combination -w203289 - hw
    calc y = algebraMap k F b + (y - algebraMap k F b) * n₀ * n₀⁻¹ := by
          rw [mul_inv_cancel_right₀ w763200.1]; ring
      _ = _ := by rw [h1]; ring
  have hBA : ∀ g ∈ B, w577343 L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hxA
      · rw [Set.mem_singleton_iff.mp h]; exact hyA
    | algebraMap r => exact w577343.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have w569935 : ∀ g ∈ L, w577343 L s g := by
    intro g hg
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := w129065.mp hg
    exact w762077 g' h (hBA g' hg') (hBA h hh) (w482950 h hh) h0 ho
  have hdvd : ∀ n : ℕ, ∀ g ∈ L, g ≠ 0 → P.v121985 g = n → P.v121985 s ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g w977443 hg0 hgn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact dvd_zero _
      obtain ⟨g₁, hg₁, rfl⟩ := w098827 g (w569935 g w977443) (Or.inr (by omega))
      have w501104 : g₁ ≠ 0 := right_ne_zero_of_mul hg0
      have w472461 := hM k F P s g₁ hs0 w501104
      have hpos := (w646408 g₁ hg₁).resolve_left w501104
      have hs := hs1.resolve_left hs0
      have := ih (P.v121985 g₁).toNat (by omega) g₁ hg₁ w501104 (by omega)
      rw [Int.toNat_of_nonneg hpos] at this
      rw [← hgn, w472461]
      exact dvd_add dvd_rfl this
  have hpos := (w885552 f hf).resolve_left w029106
  have := hdvd (P.v121985 f).toNat f (w482950 f hf) w029106 (by omega)
  rwa [Int.toNat_of_nonneg hpos] at this

theorem w670626 : w943704 := by
  intro w512847 w883164 w193190 w271495 _ hM hA hC hR hP k F _ _ _ _ Φ
  have w459568 : w030724 k F := inferInstance
  have := w459568.w734117
  set x := Φ.x with w099048
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c h
    have := Φ.hD
    rw [← w099048, h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  set K := IntermediateField.adjoin k ({x} : Set F) with hK
  have : FiniteDimensional K F := (w883164 k F x hnc).1
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element K F
  have hgen : ∀ f : F, ∃ r ∈ Algebra.adjoin k ({x, y} : Set F),
      ∃ t ∈ Algebra.adjoin k ({x, y} : Set F), f = r / t := by
    intro f
    rw [← IntermediateField.mem_adjoin_iff_div, ← IntermediateField.adjoin_simple_adjoin_simple,
      hy]
    simp
  have hint : IsIntegral K y := IsIntegral.of_finite K y
  set p : F[X] := (minpoly K y).map (algebraMap K F) with w218842
  have hpy : p.eval y = 0 := by
    rw [w218842, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have w579870 : (derivative p).eval y ≠ 0 := by
    rw [w218842, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (Irreducible.separable (minpoly.irreducible hint)).aeval_derivative_ne_zero
      (minpoly.aeval K y)
  have w639332 : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ p.coeff n = g / h := by
    intro n
    have hmem : p.coeff n ∈ K := by
      rw [w218842, Polynomial.coeff_map]
      exact ((minpoly K y).coeff n).2
    obtain ⟨g, hg, h, hh, he⟩ := IntermediateField.mem_adjoin_iff_div.mp hmem
    by_cases h0 : h = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero,
        by rw [he, h0, div_zero, zero_div]⟩
    · exact ⟨g, hg, h, hh, h0, he⟩
  choose w684781 w469849 hN hhN w595136 hNe using w639332
  have hfin : ({P : w877358 k F | ¬ P.v494659 0 x} ∪ {P | ¬ P.v494659 0 y} ∪
      {P | P.v121985 ((derivative p).eval y) ≠ 0} ∪
      ⋃ n ∈ Finset.range (p.natDegree + 1), {P : w877358 k F | P.v121985 (hN n) ≠ 0}).Finite :=
    (((w231333 w512847 x).union (w231333 w512847 y)).union
      (w512847 k F _ w579870)).union
      (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => w512847 k F (hN n) (w595136 n))
  refine hfin.subset fun P hsupp => ?_
  by_contra w373821
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not, not_exists,
    Finset.mem_range] at w373821
  obtain ⟨⟨⟨hxP, w883883⟩, hdP⟩, w003307⟩ := w373821
  apply hsupp
  obtain ⟨c, hc⟩ := w749147 hM hA hC w271495 hP P hxP
  obtain ⟨b, hb⟩ := w749147 hM hA hC w271495 hP P w883883
  have hs0 : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have w121161 : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F),
      ∃ h ∈ Algebra.adjoin k ({x} : Set F), h ≠ 0 ∧ P.v121985 h = 0 ∧ p.coeff n = g / h := by
    intro n
    by_cases hn : n < p.natDegree + 1
    · exact ⟨w684781 n, w469849 n, hN n, hhN n, w595136 n, w003307 n hn, hNe n⟩
    · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, P.v976526 hM, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  have hdvd : ∀ f ∈ Algebra.adjoin k ({x, y} : Set F), f ≠ 0 →
      P.v121985 (x - algebraMap k F c) ∣ P.v121985 f := fun f hf w029106 =>
    w086466 hM hA hC P hxP w883883 (by ring) hc hs0 hb p w121161 hpy w579870 hdP hf w029106
  have hz := P.w768506 hP
  have w333658 := P.w211839 hP
  obtain ⟨r, hr, t, ht, w098450⟩ := hgen P.v901826
  have w846707 : t ≠ 0 := by rintro rfl; rw [div_zero] at w098450; exact w333658 w098450
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_div] at w098450; exact w333658 w098450
  have he1 : P.v121985 (x - algebraMap k F c) = 1 := by
    have hd : P.v121985 (x - algebraMap k F c) ∣ 1 := by
      rw [← hz, w098450, P.w620740 hM hr0 w846707]
      exact dvd_sub (hdvd r hr hr0) (hdvd t ht w846707)
    have hpos : 0 ≤ P.v121985 (x - algebraMap k F c) := by
      have := hc.resolve_left hs0
      omega
    exact Int.eq_one_of_dvd_one hpos hd
  have hDs : Φ.D (x - algebraMap k F c) = 1 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact Φ.hD
  have w055743 : ∀ (E : Derivation k F F) (c : k), (E.restrictScalars ℤ) (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun E c => by simp
  have hpres : ∀ f ∈ P.R, Φ.D f ∈ P.R := fun f hf =>
    ((w193190 k F P _ (Φ.D.restrictScalars ℤ) 0 he1 (w055743 Φ.D)).1.mpr
      (by simp [hDs])) f hf
  have w484762 : P.v901826 ∈ P.R := (hR k F P _).mpr (Or.inr (by rw [hz]; norm_num))
  have hxR : x ∈ P.R := (hR k F P _).mpr hxP
  have hDz : P.v494659 0 (Φ.D P.v901826) := (hR k F P _).mp (hpres _ w484762)
  show -(P.v121985 (Φ.D P.v901826)) = 0
  by_cases hD0 : Φ.D P.v901826 = 0
  · rw [hD0, P.v511322, neg_zero]
  set E := (Φ.D P.v901826)⁻¹ • Φ.D with hE
  have w081051 : E P.v901826 = 1 := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hD0]
  have w169809 : E x = (Φ.D P.v901826)⁻¹ := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, w099048, Φ.hD, mul_one]
  have w634310 : ∀ f ∈ P.R, E f ∈ P.R := fun f hf =>
    ((w193190 k F P _ (E.restrictScalars ℤ) 0 hz (w055743 E)).1.mpr
      (by simp [w081051])) f hf
  have hinv : P.v494659 0 (Φ.D P.v901826)⁻¹ := by
    rw [← w169809]
    exact (hR k F P _).mp (w634310 x hxR)
  have h1 := hDz.resolve_left hD0
  have h2 := hinv.resolve_left (inv_ne_zero hD0)
  rw [P.w926864 hM hD0] at h2
  omega

end w439130.w902588
