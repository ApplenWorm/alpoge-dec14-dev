import P.M98116
import P.M02868

section

noncomputable section

namespace w403962.w278415

open w357961.w560388.w846893 MvPolynomial w403962.w846893
open w357961.w080701 (w702044)

section Helpers

variable {p : ℕ}

private theorem w444601 [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {rr : w300491 p κ (v129527 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → v129527 K fun _ : ι => n}
    {j : ℕ} {x : v129527 K fun _ : ι => n} (h1 : x ∈ w271546 p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ w271546 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ w439130.w783971 p K n k rr ⊔
      w439130.null p K n k rr τ γ U j) * w271546 p (fun _ : ι => n) K 1 k) :
    x ∈ w439130.null p K n k rr τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

private theorem w398150 {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M M' N N' : Submodule R A} (hM : M ≤ M') (hN : N ≤ N') {x : A} (hx : x ∈ M * N) :
    x ∈ M' * N' :=
  mul_le_mul' hM hN hx

private theorem w923110 [Fact p.Prime] {d r m : ℕ} (i : Fin d)
    {M : Submodule (w702044 p) (v129527 (w702044 p) (w732678 r m))}
    {M' : Submodule (w702044 p) (v129527 (w702044 p) (w463384 d r m))}
    (hM : M.map (w126839 p _ d r m i).toLinearMap ≤ M') {a : ℝ} {x : v129527 (w702044 p) (w732678 r m)}
    (hx : x ∈ M * w271546 p (w732678 r m) _ 1 a) :
    w126839 p _ d r m i x ∈ M' * w271546 p (w463384 d r m) _ 1 a := by
  have hN : (w271546 p (w732678 r m) (w702044 p) 1 a).map (w126839 p _ d r m i).toLinearMap ≤
      w271546 p (w463384 d r m) _ 1 a :=
    Submodule.map_le_iff_le_comap.2 fun Q hQ => w186019 p d r m i 1 a Q hQ
  have hx' := Submodule.mem_map_of_mem (f := (w126839 p _ d r m i).toLinearMap) hx
  rw [Submodule.map_mul] at hx'
  exact w398150 hM hN hx'

private theorem w217275 [Fact p.Prime] (d r m k : ℕ) (i : Fin d)
    (S : Set (v129527 (w702044 p) (w732678 r m))) (a b : ℝ) {x : v129527 (w702044 p) (w732678 r m)}
    (hx : x ∈ Submodule.span _ S * w271546 p (w732678 r m) _ 1 a ⊔
      w433691 p (w702044 p) r m k * w271546 p (w732678 r m) _ 1 b) :
    w126839 p _ d r m i x ∈
      Submodule.span _ ((w126839 p _ d r m i).toLinearMap '' S) *
          w271546 p (w463384 d r m) _ 1 a ⊔
        w873457 p (w702044 p) d r m k * w271546 p (w463384 d r m) _ 1 b := by
  obtain ⟨u, hu, v, w573381, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (w923110 i (Submodule.map_span _ _).le hu))
    (Submodule.mem_sup_right
      (w923110 i (w345415 p d r m k i) w573381))

private theorem w949023 [Fact p.Prime] (d r m k G : ℕ) (i : Fin d) :
    (Submodule.span (w702044 p) {w426601 p _ r m w439130.v896959.v574918.v034202 ^ G} ⊔
        w433691 p (w702044 p) r m k).map (w126839 p _ d r m i).toLinearMap ≤
      Submodule.span (w702044 p) {w199037 p (w463384 d r m) _ (X (w439130.v896959.v574918.v034202, i)) ^ G} ⊔
        w873457 p (w702044 p) d r m k := by
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (w345415 p d r m k i)
  rw [AlgHom.toLinearMap_apply, map_pow, w426601, w224726, rename_X]

private theorem w060574 [Fact p.Prime] {d r s l m κ k : ℕ} (τ : w439130.v896959.v574918 r → ℝ)
    (hk : d * (w420626 r s l m + w439130.v896959.w355979 m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → v129527 (w702044 p) (w463384 d r m))
    (hg : ∀ i, g i ∈ w271546 p (w463384 d r m) _ 1 (w420626 r s l m) ∧
      g i ∈ w271546 p (w463384 d r m) _ (fun x => τ x.1) (w391572 r s l m τ) ∧
      g i ∈ (Submodule.span _
          {w199037 p (w463384 d r m) (w702044 p) (X (w439130.v896959.v574918.v034202, i)) ^ (w439130.v896959.w355979
              m * (l - (2 * s + 1)))} ⊔
        w873457 p _ d r m k) *
          w271546 p (w463384 d r m) _ 1 (w420626 r s l m)) :
    ∏ i, g i ∈ w439130.v896959.w749925 p (w702044 p) d r m k τ (w439130.v896959.w868153 d r s l m κ τ) (w439130.v896959.v387176 d s l m κ)
        1 := by
  classical
  set G := w439130.v896959.w355979 m * (l - (2 * s + 1))
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ w420626 r s l m := Nat.cast_nonneg _
  have w942730 : (d : ℝ) * (w420626 r s l m + G) ≤ k := by exact_mod_cast hk
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (w702044 p)
      {w199037 p (w463384 d r m) (w702044 p) (X (w439130.v896959.v574918.v034202, i)) ^ G} ≤
        w271546 p (w463384 d r m) _ 1 G := fun i => by
    have hX : w199037 p (w463384 d r m) (w702044 p) (X (w439130.v896959.v574918.v034202, i)) ∈
        w271546 p (w463384 d r m) _ 1 1 := by
      simpa using w811878 (p := p) (fun _ => Nat.le_add_left 1 m)
        (isHomogeneous_X (w702044 p) (w439130.v896959.v574918.v034202, i))
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (by simpa using w539713 hX G)
  have hy : ∀ i, g i ∈ Submodule.span (w702044 p)
      {w199037 p (w463384 d r m) (w702044 p) (X (w439130.v896959.v574918.v034202, i)) ^ G} *
        w271546 p (w463384 d r m) _ 1 (w420626 r s l m) ⊔
      w873457 p _ d r m k *
        w271546 p (w463384 d r m) _ 1 (w420626 r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (w999174 (w873457 p _ d r m k) _ g
    (β := G + w420626 r s l m) le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1)
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  refine w444601 (rr := w413468 p _ d r m) (j := 0) ?_ ?_ fun _ => ?_
  · refine w282860 (w923681 _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg w579870 hG]
  · refine w282860 (w923681 _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w439130.v896959.w868153,
      w391572]
    push_cast; ring
  · obtain ⟨u, hu, v, w573381, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (w398150 ?_ (w579604 (by nlinarith [mul_nonneg w579870 hG])) hu)
      (w398150 (le_sup_right.trans le_sup_left) (w579604 (by linarith)) w573381)
    rw [Submodule.prod_span_singleton, Finset.prod_pow]
    exact le_sup_left.trans le_sup_left

end Helpers

theorem w923360 (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : w439130.v896959.w500368 d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (w702044 p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (w632393 : w199037 p _ (w702044 p) h ∈ w693388 p (w702044 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (τ : w439130.v896959.v574918 r → ℝ) (hτ : ∀ x, 0 ≤ τ x) :
    w199037 p (w463384 d r m) _ (w249105 (w702044 p) d r h κ δ 0) ∈
      (w439130.v896959.w749925 p (w702044 p) d r m k τ (w439130.v896959.w868153 d r s l m κ τ) (w439130.v896959.v387176 d s l m κ) 1 ⊔
          w873457 p (w702044 p) d r m k) *
        w271546 p (w463384 d r m) _ 1 ((w439130.v896959.w500368 d r s l m κ / 2 : ℕ) : ℝ) := by
  obtain ⟨w367731, -, w976842⟩ := w673071 s l m κ d r hd hr
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  set y := w199037 p (w732678 r m) _
    (aeval (![X w439130.v896959.v574918.a, X w439130.v896959.v574918.c - X w439130.v896959.v574918.a] : Fin 2 → MvPolynomial
        (w439130.v896959.v574918 r) (w702044 p)) h)
  have w313712 := w221173 p r s l m k hr hl (by omega) (by omega) τ hτ h δ htd
    w632393
  have w653367 : w199037 p (w463384 d r m) _ (w249105 (w702044 p) d r h κ δ 0) =
      ∏ i, w126839 p _ d r m i y := by
    simp [w249105, y, w224726, w095608]
  rw [w653367]
  have hg0 : (0 : ℝ) ≤ w685544 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ w420626 r s l m := Nat.cast_nonneg _
  have w197401 : (0 : ℝ) ≤ r * δ := by positivity
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i,
      Submodule.span (w702044 p) ((w126839 p _ d r m i).toLinearMap '' w444281 p r s l m k τ) ≤
        w271546 p (w463384 d r m) _ 1 (w420626 r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact w186019 p d r m i 1 _ Q hQ.2.1)
  have hP := (w999174 (w873457 p _ d r m k)
    (fun i => Submodule.span _ ((w126839 p _ d r m i).toLinearMap '' w444281 p r s l m k τ))
    (fun i => w126839 p _ d r m i y)
    (β := w420626 r s l m + (2 * w685544 r s l m + ((r : ℝ) + 1) * δ)) le_rfl
    (by nlinarith) (by nlinarith) hA (fun i => w217275 d r m k i _ _ _ w313712)
    (fun i => w186019 p d r m i 1 _ _ (w244708 p _ r m h δ htd))
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (w947705 d r s l m κ δ hd hr hδ)
  push_cast at hb
  have w590955 : ∏ i, Submodule.span (w702044 p)
      ((w126839 p _ d r m i).toLinearMap '' w444281 p r s l m k τ) ≤
        w439130.v896959.w749925 p (w702044 p) d r m k τ (w439130.v896959.w868153 d r s l m κ τ) (w439130.v896959.v387176 d s l m κ) 1 :=
            by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hz
    refine w060574 τ ((w389918 d r s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, w850544⟩ := hg (Finset.mem_univ i)
    rw [← w850544]
    exact ⟨w186019 p d r m i 1 _ Q hQ.2.1, w186019 p d r m i τ _ Q hQ.2.2,
      w923110 i (w949023 d r m k _ i) hQ.1⟩
  obtain ⟨u, hu, v, w573381, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (w398150 (w590955.trans le_sup_left) (w579604 ?_) hu)
    (w398150 le_sup_right (w579604 ?_) w573381)
  · nlinarith [mul_nonneg w579870 hK0]
  · nlinarith

end w403962.w278415
