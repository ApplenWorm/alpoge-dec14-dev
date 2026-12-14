module
public import P.M81242
public import P.M28704

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial Matrix
open w439130.w966260.w930355 (v721114 w689631 w526300)
open Fintype (card)

theorem w666759 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem w325991 (L : ℕ) : 0 < size L := by unfold size; positivity

theorem w366709 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem w721939 {a L : ℕ} (h : a ≤ L) : 2 ^ 2 ^ a ≤ size L := w666759 h

theorem w039982 {n a : ℕ} (h : n ≤ a) : n ≤ 2 ^ a := h.trans Nat.lt_two_pow_self.le

theorem v986156 (L : ℕ) : L ≤ size L :=
  (w039982 le_rfl).trans (w039982 le_rfl)

@[simp] theorem w231645 (a : ℕ) : w353121 a 0 = 1 := by simp [w353121]

theorem w441069 (a k : ℕ) : w353121 a (k + 1) = 1000 * (a + 1) * w353121 a k := by
  simp only [w353121, pow_succ]; ring

theorem w609903 (a k k' : ℕ) : w353121 a (k + k') = w353121 a k * w353121 a k' := by
  simp only [w353121, pow_add]

theorem w216371 (a k : ℕ) : 0 < w353121 a k := by unfold w353121; positivity

theorem w220571 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : w353121 a k ≤ w353121 a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem w915304 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : w353121 a k ≤ w353121 a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem w874242 {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : w353121 a k ≤ w353121 a' k' :=
  (w915304 k ha).trans (w220571 a' hk)

theorem w407075 (a : ℕ) : a < w353121 a 1 := by simp [w353121]; omega

theorem w160689 {a k : ℕ} (hk : 0 < k) : a < w353121 a k :=
  (w407075 a).trans_le (w220571 a hk)

theorem w415844 (a k : ℕ) : 2 * w353121 a k ≤ w353121 a (k + 1) := by
  rw [w441069]; exact Nat.mul_le_mul_right _ (by omega)

theorem w920146 {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (w477127 : X ≤ X')
    (hb : b ≤ b') (h : v721114 X b P) : v721114 X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left w477127 _))⟩

theorem w587752 {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K} (hX : 1 ≤ X)
    (w477127 : X ≤ X') (hL : L ≤ L') (h : v686540 X L y f) : v686540 X' L' y f := by
  obtain ⟨P, hP, hs, he⟩ := h
  exact ⟨P, hP, w920146 hX w477127 (w666759 hL) hs, he⟩

theorem w102877 {σ : Type} {N : ℕ} (hN : 1 ≤ N) (i : σ) :
    v721114 N 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp [totalDegree_X], ?_⟩
  rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
    w439130.w966260.w930355.w161731.w289370]
  simpa using hN

theorem w196851 {σ : Type} {N b : ℕ} (hb : 1 ≤ b) (n : ℤ) (hn : n.natAbs ≤ N) :
    v721114 N b (C n : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [show (C n : MvPolynomial σ ℤ) = monomial 0 n from rfl,
    w439130.w966260.w930355.w161731.w289370]
  exact hn.trans (by simpa using Nat.le_self_pow (by omega) N)

section Point
variable {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F)

theorem v013988 (y : z.A) : z.val y = z.φ y := by
  unfold w439130.V.v294081.val; simp [y.2]

theorem v854966 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  have := v013988 z (⟨x, hx⟩ + ⟨y, hy⟩)
  rw [map_add, ← v013988 z ⟨x, hx⟩, ← v013988 z ⟨y, hy⟩] at this
  exact this

theorem v939105 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := v013988 z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul, ← v013988 z ⟨x, hx⟩, ← v013988 z ⟨y, hy⟩] at this
  exact this

theorem v286949 {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  have := v013988 z (-⟨x, hx⟩)
  rw [map_neg, ← v013988 z ⟨x, hx⟩] at this
  exact this

theorem v701206 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [sub_eq_add_neg, v854966 z hx (z.A.neg_mem hy), v286949 z hy, sub_eq_add_neg]

theorem v245946 (n : ℤ) : z.val (n : K) = n := by
  have := v013988 z (n : z.A)
  rw [map_intCast] at this
  exact this

theorem v009364 (n : ℕ) : z.val (n : K) = n := by exact_mod_cast v245946 z n

theorem v511997 : z.val (1 : K) = 1 := by exact_mod_cast v009364 z 1

theorem v767216 : z.val (0 : K) = 0 := by exact_mod_cast v009364 z 0

theorem v082918 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∑ i ∈ s, g i) ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v767216 z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, v854966 z hg h1, h2]
    exact ⟨z.A.add_mem hg h1, rfl⟩

theorem w427006 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∏ i ∈ s, g i) ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v511997 z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, v939105 z hg h1, h2]
    exact ⟨z.A.mul_mem hg h1, rfl⟩

theorem w921950 {ι : Type} (y : ι → K) (hy : ∀ i, y i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  have e1 : aeval y P = ((aeval (fun i => (⟨y i, hy i⟩ : z.A)) P : z.A) : K) := by
    exact (MvPolynomial.comp_aeval_apply (fun i => (⟨y i, hy i⟩ : z.A))
      z.A.subtype.toIntAlgHom P).symm
  have e2 : z.val ∘ y = z.φ ∘ fun i => (⟨y i, hy i⟩ : z.A) := by
    funext i; exact v013988 z ⟨y i, hy i⟩
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, v013988, e2]
  exact MvPolynomial.comp_aeval_apply _ z.φ.toIntAlgHom P

theorem w722807 {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K) (h : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  have e1 : M.det = ((Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A)).det : K) := by
    exact ((RingHom.map_det z.A.subtype (Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A))).trans
      (congrArg Matrix.det (Matrix.ext fun i j => rfl))).symm
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, v013988, RingHom.map_det]
  congr 1
  ext i j
  exact (v013988 z ⟨M i j, h i j⟩).symm

end Point

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem w781718 {X X' L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X) (w477127 : X ≤ X') (hL : L ≤ L')
    (h : 𝒢.w799124 X L f) : 𝒢.w799124 X' L' f :=
  ⟨h.1, w587752 hX w477127 hL h.2⟩

theorem w698232 {X X' L L' : ℕ} {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X)
    (w477127 : X ≤ X') (hL : L ≤ L') (h : 𝒢.v810589 X L v) : 𝒢.v810589 X' L' v :=
  ⟨h.1, fun a i => 𝒢.w781718 hX w477127 hL (h.2 a i)⟩

theorem w944596 {X X' L L' : ℕ} {κ β : Type} [Fintype κ] [Fintype β]
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X) (w477127 : X ≤ X')
    (hL : L ≤ L') (h : 𝒢.v185676 X L v u) : 𝒢.v185676 X' L' v u :=
  ⟨𝒢.w698232 hX w477127 hL h.1, h.2⟩

theorem v339674 {a a' X X' L L' : ℕ} {ι : Type} [Fintype ι] {f : ι → 𝒢.K} (ha : a ≤ a')
    (hX : 1 ≤ X) (w477127 : X ≤ X') (hL : L ≤ L') (h : 𝒢.v502187 a X L f) : 𝒢.v502187 a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨𝒢.w781718 hX w477127 hL (h.2 l).1, (h.2 l).2⟩⟩

theorem w594278 {a X L k k' : ℕ} (hk : k' ≤ k) (h : 𝒢.w131981 a X L k) : 𝒢.w131981 a X L k' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact w920146 (by have := h.2.2.1; omega) le_rfl
    (w666759 (Nat.add_le_add_left (w220571 a hk) L)) hs

theorem w907383 {κ μ ι : Type} [Fintype μ] (P : Matrix κ μ 𝒢.K)
    (v : μ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hP : ∀ a b, P a b ∈ 𝒢.z.A)
    (w573381 : ∀ b l, v b (f l) ∈ 𝒢.z.A) :
    𝒢.w581994 (fun a => ∑ b, P a b • v b) f = P.map 𝒢.z.val * 𝒢.w581994 v f := by
  ext a l
  simp only [w581994, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  rw [show (∑ b, P a b • v b) (f l) = ∑ b, P a b * v b (f l) by simp,
    (v082918 𝒢.z _ _ fun b _ => 𝒢.z.A.mul_mem (hP a b) (w573381 b l)).2]
  exact Finset.sum_congr rfl fun b _ => v939105 𝒢.z (hP a b) (w573381 b l)

end Germ

theorem Germ.w208898 (𝒢 : Germ ℚ) {a a' X X' L L' : ℕ} {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (ha : a ≤ a') (hX : 1 ≤ X) (w477127 : X ≤ X') (hL : L ≤ L') (w513829 : 0 ≤ J)
    (h : 𝒢.v752461 a X L J f) : 𝒢.v752461 a' X' L' J f :=
  ⟨𝒢.v339674 ha hX w477127 hL h.1, h.2.trans (by gcongr)⟩

theorem w651659 {σ : Type} {N L : ℕ} (hN : 1 ≤ N) (P : MvPolynomial σ ℤ)
    (hP : v721114 N 2 P) : v721114 N (size L) P :=
  w920146 hN le_rfl (w366709 L) hP

section w410055
variable {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ}
  (w724196 : ∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.w799124 X L (y l)) → v721114 X (size L) P →
      𝒢.w799124 X (L + w353121 a 1) (aeval y P))
include w724196

theorem w282934 (hs : 𝒢.s ≤ a) (ha : 0 < a) (w073567 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.w799124 X L f) (hg : 𝒢.w799124 X L g) : 𝒢.w799124 X (L + w353121 a 1) (f + g) := by
  have hS := w439130.w966260.w930355.w633780
  have h := w724196 (Fin 2) ![f, g] (MvPolynomial.X 0 + MvPolynomial.X 1) hs w073567 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (w651659 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (w102877 (by omega) 0) (w102877 (by omega) 1)))
  simpa using h

theorem w919850 (hs : 𝒢.s ≤ a) (ha : 0 < a) (w073567 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.w799124 X L f) (hg : 𝒢.w799124 X L g) : 𝒢.w799124 X (L + w353121 a 1) (f * g) := by
  have hS := w439130.w966260.w930355.w633780
  have h := w724196 (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs w073567 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (w651659 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.2.1 (w102877 (by omega) 0) (w102877 (by omega) 1)))
  simpa using h

theorem w862878 (hs : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) {f : 𝒢.K} (hf : 𝒢.w799124 X L f) :
    𝒢.w799124 X (L + w353121 a 1) (-f) := by
  have hS := w439130.w966260.w930355.w633780
  have h := w724196 (Fin 1) ![f] (-MvPolynomial.X 0) hs w073567 hX
    (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow)
    (fun l => by fin_cases l; simpa)
    (w920146 (by omega) le_rfl (by have := w366709 L; omega)
      ((hS (Fin 1) X 1 1 (MvPolynomial.X 0) 0 hX).2.1 (w102877 (by omega) 0)))
  simpa using h

theorem w708941 (hs : 𝒢.s ≤ a) (ha : 0 < a) (w073567 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.w799124 X L f) (hg : 𝒢.w799124 X L g) : 𝒢.w799124 X (L + w353121 a 1) (f - g) := by
  have hS := w439130.w966260.w930355.w633780
  have h := w724196 (Fin 2) ![f, g] (MvPolynomial.X 0 + -MvPolynomial.X 1) hs w073567 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (w651659 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (w102877 (by omega) 0)
        ((hS (Fin 2) X 1 1 (MvPolynomial.X 1) 0 hX).2.1 (w102877 (by omega) 1))))
  simpa [sub_eq_add_neg] using h

end w410055

end w439130.V.w121505
