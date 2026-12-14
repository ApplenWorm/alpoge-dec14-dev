import P.M31581
import P.M90223
import P.M09462

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.w424436
open w581521 Matrix Finset MvPolynomial w399838.w060607
open w581521.Top (w559729)
open w399838.K.v783589 (w085240 w761550 w180934 w303121 w153067)
variable {F G : Sc} {R R' k n : ℕ} {σ τ υ ι K K' : Type} {L : w148367 n} {D : w063846} {E : w559729}

theorem w476376 (g : w265480 F) (R : ℕ) (h : k ≤ 9 := by omega) : A k R ≤ F R := (w894628 h R).trans (g.le R)
theorem w389279 (g : w265480 F) (R : ℕ) : R ≤ F R := w476376 g R (k := 0)
theorem w774495 (g : w265480 F) (b : w524132 R) : w524132 (F R) := b.trans (w389279 g R)
theorem w578259 (g : w265480 F) (b : w524132 R) (h : k ≤ 16384 := by omega) : w857491^[k] R ≤ F R := (w461592 b h).trans (w476376 g R)
theorem up (g : w265480 F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (w389279 g) h R
theorem w244288 (g : w265480 F) (b : w524132 R) (k : ℕ) : w524132 (F^[k] R) := b.trans (up g R 0 k)
theorem w961495.v858917 (h : w961495 F G) (R k : ℕ) (l : k ≤ 99 := by omega) : F^[k] R ≤ G R := (up h.1 R k 99).trans (h.2 R)
theorem w961495.w595379 (h : w961495 F G) (R : ℕ) : A 9 R ≤ G R := (h.1.le R).trans (h.v858917 R 1)
theorem w583709 (b : w524132 R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b

section
variable (l : R ≤ R')
include l
theorem w734571.mono [CommRing K] {x : σ → K} (h : w734571 R x) : w734571 R' x := fun i => w758391 (h i) l
theorem w943200.mono [CommRing K] {M : Matrix σ τ K} (h : w943200 R M) : w943200 R' M := fun i j => w758391 (h i j) l
theorem w812906.mono (h : w812906 R L) : w812906 R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem w959608 (h : w224615 D R) : w224615 D R' := ⟨h.1.trans l, (w812906.mono l ⟨h.1, h.2.1⟩).2, fun j => w758391 (h.2.2 j) l⟩
theorem w496833.mono {U : w508236 n} (h : w496833 R U) : w496833 R' U := le_trans h (Submodule.span_mono fun _ a => ⟨a.1, a.2.mono l⟩)
theorem v785579.mono (h : v785579 R E) : v785579 R' E := le_trans h (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, w758391 a.2 l⟩)
theorem w467740.mono {J r U} {A : w290879 r} {P : Lie.w290982 L J E A U} (h : w467740 R P) : w467740 R' P := ⟨h.1.mono l, fun i => (h.2 i).imp (.mono l) (.mono l)⟩
theorem w179994.mono {P} (h : w179994 R D E P) : w179994 R' D E P := ⟨w959608 l h.1, h.2.1.mono l, h.2.2.imp fun _ a => ⟨a.1, fun j => (a.2 j).mono l⟩⟩
theorem w488272.mono {U} (h : w488272 R D U) : w488272 R' D U :=
  ⟨h.1.mono l, h.2.1, h.2.2.imp fun _ a => ⟨a.1.mono l, a.2.imp fun _ c => ⟨c.1.trans l, c.2⟩⟩⟩
theorem w472791.mono (h : w472791 R D) : w472791 R' D :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h; ⟨w959608 l s, J, j, E, r, A, P, a, b, c, d, e.mono l⟩
theorem w545581.mono {c 𝔱} (h : w545581 R D c 𝔱) : w545581 R' D c 𝔱 := ⟨w959608 l h.1, h.2.1, h.2.2.1.mono l, h.2.2.2.mono l⟩
theorem w989857.mono {y t} (h : w989857 R D y t) : w989857 R' D y t := ⟨h.1, h.2.1.mono l, h.2.2.1.mono l, fun i => w943200.mono l (h.2.2.2 i)⟩
theorem w538744.mono {t H φ c} (h : w538744 R D t H φ c) : w538744 R' D t H φ c := ⟨h.1, w959608 l h.2.1, w943200.mono l h.2.2.1, h.2.2.2.mono l⟩
variable {m : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ} {y : w295602 D.n ℝ}
theorem w938946.mono {φ : Matrix (Fin D.n) (Fin k) ℚ} {e} (h : w938946 R ρ ψ a y φ e) : w938946 R' ρ ψ a y φ e :=
  ⟨h.1, w943200.mono l h.2.1, h.2.2.imp fun _ a => ⟨fun i j => w172116 (a.1 i j) l, a.2⟩⟩
theorem w413502.mono {z t e} (h : w413502 R ρ ψ a y z t e) : w413502 R' ρ ψ a y z t e :=
  let ⟨s1, s2, w624511, w886459, w407511, w215507⟩ := h.sz
  ⟨⟨h.w996675.1, h.w996675.2.mono l⟩, ⟨s1.trans l, fun i => w943200.mono l (s2 i), w943200.mono l w624511, w943200.mono l w886459, w407511.mono l, fun i => w943200.mono l (w215507 i)⟩, fun i =>
    let ⟨H, φ, c, y', t', p, q, u⟩ := h.sub i
    ⟨H, φ, c, y', t', p.mono l, q.mono l, fun j => let ⟨H', φ', c', e', p, q, v, w⟩ := u j; ⟨H', φ', c', e', p.mono l, q, v, w.mono l⟩⟩⟩
theorem w230289.mono {t} (h : w230289 R D y t) : w230289 R' D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.mono l⟩
theorem v782114.mono (h : v782114 R D) : v782114 R' D := let ⟨y, t, c⟩ := h; ⟨y, t, c.mono l⟩
theorem w452652.mono [Fintype ι] {J} {ρ : w295602 D.n ℂ →ₗ[ℂ] w441269.w892880 ι} (h : w452652 R E D J ρ) : w452652 R' E D J ρ :=
  ⟨w959608 l h.1, h.2.1.mono l, h.2.2.1.mono l, h.2.2.2.1.trans l, fun k => (h.2.2.2.2 k).mono l⟩
end
theorem w428210 : w224615 D R ↔ w812906 R D.L ∧ w734571 R D.y₀ := ⟨fun h => ⟨⟨h.1, h.2.1⟩, w105967.1 h.2.2⟩, fun h => ⟨h.1.1, h.1.2, w105967.2 h.2⟩⟩
theorem w488272.w570199 {U} (h : w488272 R D U) : Top.w488272 D U := let ⟨_, f, E, ⟨_, _, p, a, _⟩, r, _, c⟩ := h; ⟨f, E, p, a, r, c⟩
theorem w472791.w570199 (h : w472791 R D) : w926680.w472791 D := let ⟨_, J, j, E, r, A, P, a, b, c, d, _⟩ := h; ⟨J, j, E, r, A, P, a, b, c, d⟩
theorem w230289.w570199 {y t} (h : w230289 R D y t) : w926680.w230289 D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.w996675.1⟩
theorem v782114.w570199 (h : v782114 R D) : w926680.v782114 D := let ⟨y, t, c⟩ := h; ⟨y, t, c.w570199⟩

section
variable [CommRing K] [CommRing K'] {x y : K}
theorem w174985 (f : K →+* K') (h : w123946 R x) : w123946 R (f x) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply f.toIntAlgHom x P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem w661304 (f : K →+* K') (i : Function.Injective f) (h : w123946 R (f x)) : w123946 R x := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  i (((Polynomial.aeval_algHom_apply f.toIntAlgHom x P).symm.trans p.2.2.2).trans (map_zero f).symm)⟩
theorem w428646 (b : w524132 R) : w123946 R (1 : K) := Int.cast_one (R := K) ▸ w511838 (Int.ofNat_le.2 (w583709 b (k := 1))) (w583709 b)
theorem w309205 {c : ℤ} (h : w123946 R c) : |c| ≤ R := by
  simpa using ((w085240 R c (w174985 (Int.castRingHom ℂ) h)).2.2.2.2.2.2 c (by simp)).2
theorem w337737 [DecidableEq σ] (b : w524132 R) (i : σ) : w734571 R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]; split_ifs; exacts [w428646 b, w031921 (w583709 b)]
theorem w943200.map (f : K →+* K') {M : Matrix σ τ K} (h : w943200 R M) : w943200 R (M.map f) := fun i j => w174985 f (h i j)
variable (g : w265480 F) (b : w524132 R)
include g b
theorem w321025 (h : w123946 R x) (h' : w123946 R y) : w123946 (F R) (x + y) := w758391 (w467931 h h' (w583709 b)) (w578259 g b)
theorem w063907 (h : w123946 R x) (h' : w123946 R y) : w123946 (F R) (x * y) := w758391 (w722621 h h' (w583709 b)) (w578259 g b)
theorem w639463 (h : w123946 R x) (h' : w123946 R y) : w123946 (F R) (x - y) := by
  have := w467931 (w758391 h (w180749 4 R)) (w722621 (w511838 (c := -1) (by simpa using w583709 b (k := 1)) (w583709 b)) h' (w583709 b)) ((w583709 b).trans (w180749 4 R))
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact w758391 this (w578259 g b (k := 8))
theorem w060798 (h : w123946 R x) : w123946 (F R) (-x) := zero_sub x ▸ w639463 g b (w031921 (w583709 b)) h
theorem w339864 {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, w123946 R (f a)) : w123946 (F R) (∑ a ∈ s, f a) := w758391 (w430289 c h) (w578259 g b)
theorem w669405 {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, w123946 R (f a)) : w123946 (F R) (∏ a ∈ s, f a) := w758391 (w924825 c h) (w578259 g b)
theorem w229536 {s : Finset ι} {u v : ι → K} (c : #s ≤ R) (h : w734571 R u) (h' : w734571 R v) : w123946 (F R) (∑ a ∈ s, u a * v a) :=
  w758391 (w430289 (c.trans (w180749 4 R)) fun a _ => w722621 (h a) (h' a) (w583709 b)) (w578259 g b (k := 8))
theorem w173844 {s : Finset ι} {f : ι → σ → K} (c : #s ≤ R) (h : ∀ a ∈ s, w734571 R (f a)) : w734571 (F R) (∑ a ∈ s, f a) := fun i =>
  (Finset.sum_apply i s f).symm ▸ w339864 g b c fun a m => h a m i
theorem w073037 {s : Finset ι} {f : ι → Matrix σ τ K} (c : #s ≤ R) (h : ∀ a ∈ s, w943200 R (f a)) : w943200 (F R) (∑ a ∈ s, f a) := fun i j =>
  (Matrix.sum_apply i j s f).symm ▸ w339864 g b c fun a m => h a m i j
theorem w931953 [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {v : τ → K} (h : w943200 R M) (h' : w734571 R v) : w734571 (F R) (M *ᵥ v) :=
  fun i => w229536 g b c (h i) h'
theorem w047662 [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {N : Matrix τ υ K} (h : w943200 R M) (h' : w943200 R N) : w943200 (F R) (M * N) :=
  fun i j => w229536 g b c (h i) (h' · j)
theorem w365017 [Fintype τ] [DecidableEq τ] (c : Fintype.card τ ≤ R) {M : Matrix τ τ K} (h : w943200 R M) : w123946 (F R) M.det := by
  rw [det_apply']
  refine w758391 (w430289 (R := w857491^[8] R) ?_ fun p _ => w722621 (w511838 ?_ ((w583709 b).trans (w180749 4 R))) (w924825 c fun i _ => h _ i)
    ((w583709 b).trans (w180749 4 R))) (w578259 g b (k := 12))
  · rw [card_univ, Fintype.card_perm]
    exact ((Nat.factorial_le c).trans (w414567 R)).trans (w761155 (k := 1) (by omega) R)
  · rw [Int.isUnit_iff_abs_eq.1 (Units.isUnit _)]
    exact Int.ofNat_le.2 ((w583709 b (k := 1)).trans (w180749 4 R))
theorem w027277 (h : k ≤ R) : 3 ^ k ≤ F R := (v049081 ((w583709 b).trans (Nat.le_add_right _ _)) (h.trans (Nat.le_add_right _ _))).trans (w578259 g b (k := 1))
theorem w502888 (h : k ≤ R) (h' : n ≤ R) : k + n ≤ F R := le_trans (show _ ≤ w857491 R by nlinarith [v032406 R]) (w578259 g b (k := 1))
omit b
theorem w747043 (s : w812906 R L) {v : w295602 n K} (h : w734571 R v) : w943200 (F R) (ad L K v) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact w229536 g s.1 ((card_fin n).trans_le s.2.1) h fun a => w511838 (s.2.2 a i j) (w583709 s.1)
theorem w036493 (s : w812906 R L) {v w : w295602 n K} (h : w734571 R v) (h' : w734571 R w) : w734571 (F (F R)) (ad L K v *ᵥ w) :=
  w931953 g (w774495 g s.1) (((Fintype.card_fin n).trans_le s.2.1).trans (w389279 g R)) (w747043 g s h) (h'.mono (w389279 g R))
theorem w122134 (s : w812906 R L) : w943200 (F^[3] R) (w825663 L K) := fun i j => by
  have c := fun k => ((Fintype.card_fin n).trans_le s.2.1).trans (up g R 0 k)
  have := w581521.L.w891079 (L := L) (R := K) (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at this
  exact (show w825663 L K i j = _ from this) ▸ w339864 g (w244288 g s.1 2) (c 2) fun a _ =>
    w047662 g (w774495 g s.1) (c 1) (w747043 g s (w337737 s.1 i)) (w747043 g s (w337737 s.1 j)) a a
end
theorem w893954 {m : ℕ} {φ : Matrix (Fin n) (Fin m) ℚ} (h : w599178 R φ) : w496833 R (LinearMap.range φ.mulVecLin) :=
  (range_mulVecLin φ).le.trans (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨Pi.single j 1, mulVec_single_one φ j⟩, (h · j)⟩))

end w399838.w424436
