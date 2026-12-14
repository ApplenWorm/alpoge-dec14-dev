import P.M31420
import P.M99980

open Finset Real

namespace w387988

open w341667
private lemma w272540 {R : Type*} [CommRing R] (Q : QuadraticForm R (Fin 2 → R)) (x y : R) :
    Q ![x, y] = Q ![1, 0] * x ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x * y +
      Q ![0, 1] * y ^ 2 := by
  have w573381 : (![x, y] : Fin 2 → R) = x • ![1, 0] + y • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hp : Q (x • ![1, 0] + y • ![0, 1]) = QuadraticMap.polar Q (x • ![1, 0]) (y • ![0, 1]) +
      Q (x • ![1, 0]) + Q (y • ![0, 1]) := by
    simp only [QuadraticMap.polar]; ring
  rw [w573381, hp, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.map_smul,
    QuadraticMap.map_smul]
  simp only [smul_eq_mul]
  ring

private lemma w842527 {K : Type*} [Field K] (Q : QuadraticForm K (Fin 2 → K))
    (hQ : Q.Anisotropic) (h2 : (2 : K) ≠ 0) :
    Q ![1, 0] ≠ 0 ∧ Q ![0, 1] ≠ 0 ∧
      4 * Q ![1, 0] * Q ![0, 1] - QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 ≠ 0 := by
  have w754179 : Q ![1, 0] ≠ 0 := fun h => by
    have := congrFun (hQ _ h) 0; simp at this
  refine ⟨w754179, fun h => by have := congrFun (hQ _ h) 1; simp at this, fun h => ?_⟩
  set β := QuadraticMap.polar Q ![1, 0] ![0, 1]
  have hz : Q ![β, -2 * Q ![1, 0]] = 0 := by
    rw [w272540]; linear_combination (Q ![1, 0]) * h
  have := congrFun (hQ _ hz) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, neg_mul, neg_eq_zero,
    mul_eq_zero] at this
  tauto

private def w062288 (a b : ℕ) : Finset (ℤ × ℤ) := Icc (-(a : ℤ)) a ×ˢ Icc (-(b : ℤ)) b

private lemma w071402 {a b : ℕ} {z : ℤ × ℤ} :
    z ∈ w062288 a b ↔ (-(a : ℤ) ≤ z.1 ∧ z.1 ≤ a) ∧ (-(b : ℤ) ≤ z.2 ∧ z.2 ≤ b) := by
  simp [w062288, mem_product, mem_Icc]

private lemma w103120 (a b : ℕ) : (w062288 a b).card = (2 * a + 1) * (2 * b + 1) := by
  simp only [w062288, card_product, Int.card_Icc]
  rw [show ((a : ℤ) + 1 - -(a : ℤ)).toNat = 2 * a + 1 by omega,
    show ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 by omega]

private def w644564 (p : ℕ) (α β γ : ZMod p) (s t : ℤ × ℤ) : ZMod p :=
  2 * α * s.1 * t.1 + β * (s.1 * t.2 + s.2 * t.1) + 2 * γ * s.2 * t.2

private lemma w190470 {p : ℕ} {n : ℤ} (hn : n ≠ 0) (h : |n| < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun hd => hn (Int.eq_zero_of_abs_lt_dvd hd h)

private lemma w528489 {p : ℕ} {m n : ℤ} (h : |m - n| < p) (he : (m : ZMod p) = n) : m = n := by
  by_contra w713276
  exact w190470 (sub_ne_zero.2 w713276) h (by push_cast; rw [he, sub_self])

private lemma w172380 {p : ℕ} [Fact p.Prime] {α β γ : ZMod p} {b : ℕ} (hγ : 2 * γ ≠ 0)
    (hp : 2 * b < p) {s t t' : ℤ × ℤ} (hs : s.1 = 0) (w344415 : s.2 ≠ 0) (w718680 : |s.2| < p)
    (ht : -(b : ℤ) ≤ t.2 ∧ t.2 ≤ b) (ht' : -(b : ℤ) ≤ t'.2 ∧ t'.2 ≤ b) (h1 : t.1 = t'.1)
    (hP : w644564 p α β γ s t = 0) (hP' : w644564 p α β γ s t' = 0) : t.2 = t'.2 := by
  have hc := w190470 (p := p) w344415 w718680
  simp only [w644564, hs, Int.cast_zero, h1] at hP hP'
  have e : (s.2 : ZMod p) * (2 * γ * (t.2 - t'.2)) = 0 := by linear_combination hP - hP'
  rcases mul_eq_zero.1 e with h | h
  · exact absurd h hc
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hγ
  refine w528489 ?_ (sub_eq_zero.1 h)
  have : (2 * b : ℤ) < p := by exact_mod_cast hp
  rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]

private lemma w697200 {p : ℕ} (α β γ : ZMod p) (s t : ℤ × ℤ) :
    w644564 p α β γ s t = w644564 p α β γ t s := by
  simp only [w644564]; ring

private lemma w937471 {p : ℕ} [Fact p.Prime] (α β γ : ZMod p) (a b : ℕ) (hγ : 2 * γ ≠ 0)
    (hdisc : 4 * α * γ - β ^ 2 ≠ 0) (hab : a ≤ b) (hp : 2 * b < p) :
    ((w062288 a b ×ˢ w062288 a b).filter fun z => w644564 p α β γ z.1 z.2 = 0).card ≤
      4 * (w062288 a b).card + ((((w062288 a b).filter fun s => s.1 ≠ 0) ×ˢ
        ((w062288 a b).filter fun s => s.1 ≠ 0)).filter fun z =>
          ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card := by
  set w720778 := w062288 a b
  set X := (w720778 ×ˢ w720778).filter fun z => w644564 p α β γ z.1 z.2 = 0
  have hpb : (2 * b : ℤ) < p := by exact_mod_cast hp
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
  have w221125 : ∀ z ∈ w720778, |z.1| < p := fun z hz => by
    rw [w071402] at hz; rw [abs_lt]; constructor <;> linarith [hz.1.1, hz.1.2]
  have w652699 : ∀ z ∈ w720778, |z.2| < p := fun z hz => by
    rw [w071402] at hz; rw [abs_lt]; constructor <;> linarith [hz.2.1, hz.2.2]
  have w956671 : ∀ z, z ∈ X ↔ (z.1 ∈ w720778 ∧ z.2 ∈ w720778) ∧ w644564 p α β γ z.1 z.2 = 0 := fun z => by
    simp only [X, mem_filter, mem_product]
  set w214124 := X.filter fun z => z.1 = 0
  set w778853 := X.filter fun z => z.2 = 0
  set w468464 := X.filter fun z => z.1 ≠ 0 ∧ z.1.1 = 0
  set w441309 := X.filter fun z => z.2 ≠ 0 ∧ z.2.1 = 0
  set w803503 := X.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0
  have hcover : X ⊆ w214124 ∪ w778853 ∪ w468464 ∪ w441309 ∪ w803503 := by
    intro z hz
    simp only [w214124, w778853, w468464, w441309, w803503, mem_union, mem_filter]
    by_cases h0 : z.1 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, h0⟩)))
    by_cases h1 : z.2 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, h1⟩)))
    by_cases h2 : z.1.1 = 0
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h0, h2⟩))
    by_cases h3 : z.2.1 = 0
    · exact Or.inl (Or.inr ⟨hz, h1, h3⟩)
    exact Or.inr ⟨hz, h2, h3⟩
  have c0 : w214124.card ≤ w720778.card := by
    refine card_le_card_of_injOn (fun z => z.2) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz); exact mem_coe.2 ((w956671 z).1 hz.1).1.2
    · have hz := mem_filter.1 (mem_coe.1 hz); have hz' := mem_filter.1 (mem_coe.1 hz')
      exact Prod.ext (hz.2.trans hz'.2.symm) h
  have c1 : w778853.card ≤ w720778.card := by
    refine card_le_card_of_injOn (fun z => z.1) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz); exact mem_coe.2 ((w956671 z).1 hz.1).1.1
    · have hz := mem_filter.1 (mem_coe.1 hz); have hz' := mem_filter.1 (mem_coe.1 hz')
      exact Prod.ext h (hz.2.trans hz'.2.symm)
  have c2 : w468464.card ≤ w720778.card := by
    refine card_le_card_of_injOn (fun z => (z.2.1, z.1.2)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := (w956671 z).1 (mem_filter.1 (mem_coe.1 hz)).1
      have h1 := w071402.1 hz.1.1
      have h2 := w071402.1 hz.1.2
      exact mem_coe.2 (w071402.2 ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩,
        ⟨h1.2.1, h1.2.2⟩⟩)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      have hz' := mem_filter.1 (mem_coe.1 hz')
      have w663348 := (w956671 z).1 hz.1
      have w948659 := (w956671 z').1 hz'.1
      simp only [Prod.mk.injEq] at h
      have hs : z.1 = z'.1 := Prod.ext (hz.2.2.trans hz'.2.2.symm) h.2
      have w344415 : z.1.2 ≠ 0 := fun h0 => hz.2.1 (Prod.ext hz.2.2 h0)
      have ht := w172380 hγ hp hz.2.2 w344415 (w652699 _ w663348.1.1)
        (w071402.1 w663348.1.2).2 (w071402.1 w948659.1.2).2 h.1 w663348.2 (hs ▸ w948659.2)
      exact Prod.ext hs (Prod.ext h.1 ht)
  have w915672 : w441309.card ≤ w720778.card := by
    refine card_le_card_of_injOn (fun z => (z.1.1, z.2.2)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := (w956671 z).1 (mem_filter.1 (mem_coe.1 hz)).1
      have h1 := w071402.1 hz.1.1
      have h2 := w071402.1 hz.1.2
      exact mem_coe.2 (w071402.2 ⟨h1.1, h2.2⟩)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      have hz' := mem_filter.1 (mem_coe.1 hz')
      have w663348 := (w956671 z).1 hz.1
      have w948659 := (w956671 z').1 hz'.1
      simp only [Prod.mk.injEq] at h
      have ht : z.2 = z'.2 := Prod.ext (hz.2.2.trans hz'.2.2.symm) h.2
      have w342257 : z.2.2 ≠ 0 := fun h0 => hz.2.1 (Prod.ext hz.2.2 h0)
      have hP := w663348.2
      have hP' := w948659.2
      rw [w697200] at hP hP'
      have hs := w172380 hγ hp hz.2.2 w342257 (w652699 _ w663348.1.2)
        (w071402.1 w663348.1.1).2 (w071402.1 w948659.1.1).2 h.1 hP (ht ▸ hP')
      exact Prod.ext (Prod.ext h.1 hs) ht
  have w905775 : w803503.card ≤ ((((w062288 a b).filter fun s => s.1 ≠ 0) ×ˢ
      ((w062288 a b).filter fun s => s.1 ≠ 0)).filter fun z =>
        ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card := by
    set S := w720778.filter fun s => s.1 ≠ 0
    let first : ℤ × ℤ → ZMod p := fun t => 2 * α * t.1 + β * t.2
    let second : ℤ × ℤ → ZMod p := fun t => β * t.1 + 2 * γ * t.2
    set T := w720778.filter fun t => t.1 ≠ 0 ∧ second t ≠ 0
    let slope : ℤ × ℤ → ZMod p := fun s => (s.2 : ZMod p) / s.1
    let w065835 : ℤ × ℤ → ZMod p := fun t => -first t / second t
    have hS : ∀ s ∈ S, (s.1 : ZMod p) ≠ 0 := fun s hs => by
      have hs := mem_filter.1 hs; exact w190470 hs.2 (w221125 _ hs.1)
    have hsub : w803503 ⊆ (S ×ˢ T).filter fun z => slope z.1 = w065835 z.2 := by
      intro z hz
      have hz := mem_filter.1 hz
      have w663348 := (w956671 z).1 hz.1
      have hs1 : (z.1.1 : ZMod p) ≠ 0 := w190470 hz.2.1 (w221125 _ w663348.1.1)
      have w038255 : (z.2.1 : ZMod p) ≠ 0 := w190470 hz.2.2 (w221125 _ w663348.1.2)
      have hP : first z.2 * z.1.1 + second z.2 * z.1.2 = 0 := by
        have := w663348.2; simp only [w644564] at this; simp only [first, second]
        linear_combination this
      have w114966 : second z.2 ≠ 0 := by
        intro h0
        rw [h0, zero_mul, add_zero] at hP
        have hf : first z.2 = 0 := (mul_eq_zero.1 hP).resolve_right hs1
        have : (4 * α * γ - β ^ 2) * z.2.1 = 0 := by
          simp only [first, second] at hf h0; linear_combination 2 * γ * hf - β * h0
        exact (mul_eq_zero.1 this).elim hdisc w038255
      simp only [mem_filter, mem_product, S, T]
      refine ⟨⟨⟨w663348.1.1, hz.2.1⟩, w663348.1.2, hz.2.2, w114966⟩, ?_⟩
      simp only [slope, w065835]
      rw [div_eq_div_iff hs1 w114966]
      linear_combination hP
    have hT : ((T ×ˢ T).filter fun z => w065835 z.1 = w065835 z.2) ⊆
        (S ×ˢ S).filter fun z => slope z.1 = slope z.2 := by
      intro z hz
      simp only [mem_filter, mem_product, S, T] at hz ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, w911673⟩, h⟩ := hz
      refine ⟨⟨⟨h1, h2⟩, h4, h5⟩, ?_⟩
      have w306810 := w190470 (p := p) h2 (w221125 _ h1)
      have w895170 := w190470 (p := p) h5 (w221125 _ h4)
      simp only [w065835, slope] at h ⊢
      rw [div_eq_div_iff h3 w911673] at h
      rw [div_eq_div_iff w306810 w895170]
      have : (4 * α * γ - β ^ 2) * ((z.1.2 : ZMod p) * z.2.1 - z.2.2 * z.1.1) = 0 := by
        simp only [first, second] at h; linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdisc)
    have hD : ((S ×ˢ S).filter fun z => slope z.1 = slope z.2) =
        (S ×ˢ S).filter fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1 := by
      refine filter_congr fun z hz => ?_
      have hz := mem_product.1 hz
      simp only [slope]
      exact div_eq_div_iff (hS _ hz.1) (hS _ hz.2)
    have key := w728564 S T slope w065835
    have hc1 := card_le_card hsub
    have w009678 := card_le_card hT
    rw [hD] at key w009678
    omega
  calc X.card ≤ (w214124 ∪ w778853 ∪ w468464 ∪ w441309 ∪ w803503).card := card_le_card hcover
    _ ≤ w214124.card + w778853.card + w468464.card + w441309.card + w803503.card := by
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        exact card_union_le _ _
    _ ≤ 4 * w720778.card + w803503.card := by omega
    _ ≤ _ := Nat.add_le_add_left w905775 _
private lemma w698220 {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    (((((w062288 a b).filter fun s => s.1 ≠ 0) ×ˢ ((w062288 a b).filter fun s => s.1 ≠ 0)).filter
      fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card : ℝ) ≤
      (2 * (((2 * a * b : ℕ) : ℤ) / p : ℤ) + 1) *
        (2 * b * (4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2)) + (2 * a + 1) ^ 2) := by
  set K : ℤ := ((2 * a * b : ℕ) : ℤ) / p
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hK : 0 ≤ K := Int.ediv_nonneg (by positivity) hp0.le
  set w786757 := (Icc (-(a : ℤ)) a).filter (· ≠ 0)
  set w245446 := Icc (-(b : ℤ)) b
  set T := (((w786757 ×ˢ w786757) ×ˢ Icc (-K) K) ×ˢ (w245446 ×ˢ w245446)).filter
    fun q : ((ℤ × ℤ) × ℤ) × (ℤ × ℤ) => q.1.1.1 * q.2.2 - q.1.1.2 * q.2.1 = q.1.2 * (p : ℤ)
  have h1 : ((((w062288 a b).filter fun s => s.1 ≠ 0) ×ˢ ((w062288 a b).filter fun s => s.1 ≠ 0)).filter
      fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card ≤ T.card := by
    refine card_le_card_of_injOn (fun z => (((z.1.1, z.2.1), (z.1.1 * z.2.2 - z.2.1 * z.1.2) / p),
      (z.1.2, z.2.2))) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      obtain ⟨⟨hs, hs1⟩, ht, w038255⟩ := And.intro (mem_filter.1 (mem_product.1 hz.1).1)
        (mem_filter.1 (mem_product.1 hz.1).2)
      rw [w071402] at hs ht
      have hdvd : (p : ℤ) ∣ z.1.1 * z.2.2 - z.2.1 * z.1.2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; linear_combination -hz.2
      have hk := Int.ediv_mul_cancel hdvd
      set k := (z.1.1 * z.2.2 - z.2.1 * z.1.2) / p
      have hxv : |z.1.1 * z.2.2| ≤ a * b := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 hs.1) (abs_le.2 ht.2) (abs_nonneg _) (by positivity)
      have w003997 : |z.2.1 * z.1.2| ≤ a * b := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ht.1) (abs_le.2 hs.2) (abs_nonneg _) (by positivity)
      have w690176 := abs_le.1 hxv
      have w550944 := abs_le.1 w003997
      have w388925 : (((2 * a * b : ℕ) : ℤ)) = 2 * a * b := by push_cast; ring
      have w578897 : k ≤ K := Int.le_ediv_of_mul_le hp0 (by rw [hk, w388925]; linarith)
      have w053627 : -k ≤ K := Int.le_ediv_of_mul_le hp0 (by rw [neg_mul, hk, w388925]; linarith)
      refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
      · simp only [mem_product, mem_filter, mem_Icc, w786757, w245446]
        exact ⟨⟨⟨⟨hs.1, hs1⟩, ht.1, w038255⟩, by linarith, w578897⟩, hs.2, ht.2⟩
      · simp only
        rw [hk]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩ := h
      exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)
  have h2 : T.card = ∑ q ∈ (w786757 ×ˢ w786757) ×ˢ Icc (-K) K,
      ((w245446 ×ˢ w245446).filter fun w => q.1.1 * w.2 - q.1.2 * w.1 = q.2 * (p : ℤ)).card :=
    w861787 _ _ (fun (q : (ℤ × ℤ) × ℤ) (w : ℤ × ℤ) => q.1.1 * w.2 - q.1.2 * w.1 = q.2 * (p : ℤ))
  have hb : (0 : ℤ) ≤ b := by positivity
  have h3 : (T.card : ℝ) ≤ ∑ q ∈ (w786757 ×ˢ w786757) ×ˢ Icc (-K) K,
      (2 * (b : ℤ) * Int.gcd q.1.1 q.1.2 / |((q.1.1 : ℤ) : ℝ)| + 1 : ℝ) := by
    rw [h2, Nat.cast_sum]
    refine sum_le_sum fun q hq => ?_
    have hx : q.1.1 ≠ 0 := (mem_filter.1 (mem_product.1 (mem_product.1 hq).1).1).2
    have := w992350 q.1.1 q.1.2 (q.2 * (p : ℤ)) b hx hb
    push_cast at this ⊢
    exact this
  have w601450 : (((Icc (-K) K).card : ℕ) : ℝ) = 2 * K + 1 := by
    rw [Int.card_Icc]
    have : (((K + 1 - -K).toNat : ℕ) : ℤ) = 2 * K + 1 := by omega
    exact_mod_cast this
  have w093696 : ((w786757.card : ℕ) : ℝ) ≤ 2 * a + 1 := by
    have : w786757.card ≤ (Icc (-(a : ℤ)) a).card := card_filter_le _ _
    rw [Int.card_Icc] at this
    have h' : w786757.card ≤ 2 * a + 1 := by omega
    exact_mod_cast h'
  have hsum : ∑ x ∈ w786757, ∑ y ∈ w786757, (Int.gcd x y : ℝ) / |(x : ℝ)| ≤
      4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2) := w942008 a
  rw [sum_product, sum_product] at h3
  simp only [sum_const, w601450, nsmul_eq_mul] at h3
  simp only [← mul_sum] at h3
  push_cast at h3
  have h4 : ∑ x ∈ w786757, ∑ y ∈ w786757, (2 * (b : ℝ) * Int.gcd x y / |(x : ℝ)| + 1) ≤
      2 * b * (4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2)) + (2 * a + 1) ^ 2 := by
    have e : ∑ x ∈ w786757, ∑ y ∈ w786757, (2 * (b : ℝ) * Int.gcd x y / |(x : ℝ)| + 1) =
        2 * b * ∑ x ∈ w786757, ∑ y ∈ w786757, (Int.gcd x y : ℝ) / |(x : ℝ)| + (w786757.card : ℝ) * w786757.card := by
      rw [mul_sum]
      simp only [mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      ring
    rw [e]
    have w192994 : (0 : ℝ) ≤ w786757.card := by positivity
    have : (w786757.card : ℝ) * w786757.card ≤ (2 * a + 1) ^ 2 := by nlinarith
    have hb' : (0 : ℝ) ≤ 2 * b := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum hb']
  have hK' : (0 : ℝ) ≤ 2 * K + 1 := by
    have : (0 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  calc _ ≤ (T.card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hK'

private lemma w900794 {p : ℕ} [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (A B : ℕ) :
    ((w062288 A B ×ˢ w062288 A B).filter fun z =>
        Q ![(z.1.1 : ZMod p), z.1.2] = Q ![(z.2.1 : ZMod p), z.2.2]).card ≤
      ((w062288 (2 * A) (2 * B) ×ˢ w062288 (2 * A) (2 * B)).filter fun z =>
        w644564 p (Q ![1, 0]) (QuadraticMap.polar Q ![1, 0] ![0, 1]) (Q ![0, 1]) z.1 z.2 = 0).card := by
  refine card_le_card_of_injOn
    (fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), (z.1.1 + z.2.1, z.1.2 + z.2.2)))
    (fun z hz => ?_) (fun z hz z' hz' h => ?_)
  · obtain ⟨hm, hq⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨hu, w573381⟩ := mem_product.1 hm
    rw [w071402] at hu w573381
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨w071402.2 ?_, w071402.2 ?_⟩, ?_⟩)
    · push_cast; omega
    · push_cast; omega
    · rw [w272540 Q (z.1.1 : ZMod p) (z.1.2 : ZMod p),
        w272540 Q (z.2.1 : ZMod p) (z.2.2 : ZMod p)] at hq
      simp only [w644564]
      push_cast
      linear_combination 2 * hq
  · simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))

theorem w627292 : w756843 := by
  intro p _ Q A B s hQ hA1 hAB hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    have := w190470 (p := p) (n := 2) (by norm_num)
      (by rw [abs_of_pos (by norm_num)]; exact_mod_cast (by omega : 2 < p))
    exact_mod_cast this
  obtain ⟨-, hγ, hdisc⟩ := w842527 Q hQ hp2
  set α := Q ![1, 0]
  set β := QuadraticMap.polar Q ![1, 0] ![0, 1]
  set γ := Q ![0, 1]
  set f : ℤ × ℤ → ZMod p := fun w => Q ![(w.1 : ZMod p), (w.2 : ZMod p)]
  have hs : ((s : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hE : ((w062288 A B ×ˢ w062288 A B).filter fun z => f z.1 = ((s : ℤ) : ZMod p) * f z.2).card ≤
      ((w062288 A B ×ˢ w062288 A B).filter fun z => f z.1 = f z.2).card := by
    have key := w728564 (w062288 A B) (w062288 A B) f (fun w => ((s : ℤ) : ZMod p) * f w)
    have hG : ((w062288 A B ×ˢ w062288 A B).filter fun z =>
        ((s : ℤ) : ZMod p) * f z.1 = ((s : ℤ) : ZMod p) * f z.2) =
        (w062288 A B ×ˢ w062288 A B).filter fun z => f z.1 = f z.2 :=
      filter_congr fun z _ => mul_right_inj' hs
    rw [hG] at key
    omega
  have hO := w937471 α β γ (2 * A) (2 * B) (mul_ne_zero hp2 hγ) hdisc (by omega) (by omega)
  have hC := w698220 (p := p) (2 * A) (2 * B)
  have hV := w900794 Q A B
  set D := ((((w062288 (2 * A) (2 * B)).filter fun s => s.1 ≠ 0) ×ˢ
    ((w062288 (2 * A) (2 * B)).filter fun s => s.1 ≠ 0)).filter fun z =>
      ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card
  set K : ℤ := (((2 * (2 * A) * (2 * B) : ℕ) : ℤ) / p)
  set H := ∑ d ∈ Icc 1 (2 * A), (1 / (d : ℝ))
  have w046396 : ((w062288 (2 * A) (2 * B)).card : ℝ) = (4 * A + 1) * (4 * B + 1) := by
    rw [w103120]; push_cast; ring
  have w520027 : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have w668793 : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w826553 : 0 ≤ log (A : ℝ) := log_nonneg w520027
  set L := 1 + log (A : ℝ)
  have hL : 1 ≤ L := by linarith
  have w152520 : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have hH : H ≤ 2 * L := by
    have h1 := w697718 (2 * A)
    have h2 : log ((2 * A : ℕ) : ℝ) = log 2 + log A := by
      push_cast; exact log_mul (by norm_num) (by positivity)
    have h3 := log_two_lt_d9
    rw [h2] at h1
    simp only [L]
    linarith
  have hK0 : (0 : ℝ) ≤ K := by
    have : (0 : ℤ) ≤ K := Int.ediv_nonneg (by positivity) (by positivity)
    exact_mod_cast this
  have hK : (K : ℝ) ≤ 8 * (A * B / p) := by
    have h1 : K * (p : ℤ) ≤ ((2 * (2 * A) * (2 * B) : ℕ) : ℤ) := Int.ediv_mul_le _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have h2 : (K : ℝ) * p ≤ 8 * A * B := by
      have : ((K * (p : ℤ) : ℤ) : ℝ) ≤ (((2 * (2 * A) * (2 * B) : ℕ) : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at this
      linarith
    rw [mul_div_assoc', le_div_iff₀ hp0]
    linarith
  set Y := (A : ℝ) * B / p
  have hY : 0 ≤ Y := by positivity
  set M := (A : ℝ) * B
  have hM : 1 ≤ M := by nlinarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have w171581 : (4 * A + 1) * (4 * B + 1) ≤ 25 * M := by nlinarith
  have hsq : (2 * ((2 * A : ℕ) : ℝ) + 1) ^ 2 ≤ 25 * M := by push_cast; nlinarith
  have w775326 : H ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have w522194 : 2 * ((2 * B : ℕ) : ℝ) * (4 * ((2 * A : ℕ) * H ^ 2)) + (2 * ((2 * A : ℕ) : ℝ) + 1) ^ 2 ≤
      153 * M * L ^ 2 := by
    push_cast at hsq ⊢
    nlinarith
  have w623877 : 2 * (K : ℝ) + 1 ≤ 16 * (1 + Y) := by linarith
  have hD : (D : ℝ) ≤ 16 * (1 + Y) * (153 * M * L ^ 2) := by
    refine hC.trans (mul_le_mul w623877 w522194 (by positivity) (by positivity))
  have hchain : ((w062288 A B ×ˢ w062288 A B).filter fun z => f z.1 = ((s : ℤ) : ZMod p) * f z.2).card ≤
      4 * (w062288 (2 * A) (2 * B)).card + D := hE.trans (hV.trans hO)
  have w688553 : (((w062288 A B ×ˢ w062288 A B).filter fun z =>
      f z.1 = ((s : ℤ) : ZMod p) * f z.2).card : ℝ) ≤ 4 * ((4 * A + 1) * (4 * B + 1)) + D := by
    rw [← w046396]; exact_mod_cast hchain
  have hfin : 4 * ((4 * A + 1) * (4 * B + 1)) + (D : ℝ) ≤ 10 ^ 5 * (1 + Y) * M * L ^ 2 := by
    have : 0 ≤ Y * M * L ^ 2 := by positivity
    nlinarith
  exact w688553.trans hfin

end w387988
