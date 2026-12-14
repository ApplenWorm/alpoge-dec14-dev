import Mathlib
import P.M20694
import P.M08580

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Polynomial

variable {L : Type} [Field L]

namespace C

noncomputable def w431820 {W : Type*} [AddCommGroup W] [Module L W] (w131897 : L[X][X])
    (w603763 : W →ₗ[L] L[X][X]) (r s : ℕ) : (W × w870571 (L := L) r s) →ₗ[L] L[X][X] :=
  w603763.comp (LinearMap.fst L W (w870571 r s)) - (LinearMap.mulLeft L w131897).comp
    ((w870571 r s).subtype.comp (LinearMap.snd L W (w870571 r s)))

theorem w575547 {W : Type*} [AddCommGroup W] [Module L W] (w131897 : L[X][X])
    (w603763 : W →ₗ[L] L[X][X]) (r s : ℕ) (x : W × w870571 (L := L) r s) :
    w431820 w131897 w603763 r s x = w603763 x.1 - w131897 * (x.2 : L[X][X]) := rfl

noncomputable def w035672 : L[X] →ₗ[L] L[X][X] where
  toFun u := C u
  map_add' u v := map_add C u v
  map_smul' c u := by simp [Polynomial.smul_C]

noncomputable def w641097 (G : L[X][X]) (r s n : ℕ) :
    (w870571 (L := L) r s × degreeLT L n) →ₗ[L] L[X][X] :=
  (LinearMap.mulRight L G).comp ((w870571 r s).subtype.comp (LinearMap.fst L _ _)) -
    w035672.comp ((degreeLT L n).subtype.comp (LinearMap.snd L _ _))

theorem w017657 (G : L[X][X]) (r s n : ℕ) (c : w870571 (L := L) r s × degreeLT L n) :
    w641097 G r s n c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) := rfl

noncomputable def v765438 (w131897 : L[X][X]) (r s : ℕ) : w870571 (L := L) r s →ₗ[L] L[X][X] :=
  (LinearMap.mulLeft L w131897).comp (w870571 r s).subtype

theorem w089709 (w131897 : L[X][X]) (r s : ℕ) (R : w870571 (L := L) r s) :
    v765438 w131897 r s R = w131897 * (R : L[X][X]) := rfl

end C

theorem v739701 {w131897 : L[X][X]} (w186381 : w131897 ≠ 0) {p q : ℕ} (hp : w166291 w131897 ≤ p) (hq : w901615 w131897 ≤ q)
    {W : Type*} [AddCommGroup W] [Module L W] (w603763 : W →ₗ[L] L[X][X])
    (hps : ∀ c, w603763 c ∈ box p q)
    (hW : (p + 1) * (q + 1) - (p + 1 - w166291 w131897) * (q + 1 - w901615 w131897) < Module.finrank L W) :
    ∃ c, c ≠ 0 ∧ w131897 ∣ w603763 c := by
  classical
  set a := w166291 w131897
  set b := w901615 w131897
  have hmem : ∀ x : W × w018216.C.w870571 (L := L) (p - a) (q - b),
      w603763 x.1 - w131897 * (x.2 : L[X][X]) ∈ w018216.C.w870571 (L := L) p q := by
    intro x
    have h1 := w018216.C.w580702 (p := a) (q := b) ⟨le_rfl, le_rfl⟩
      (w018216.C.w908613.mp x.2.2)
    have h2 := w018216.C.w570544 (L := L) (by omega : a + (p - a) ≤ p) (by omega : b + (q - b) ≤ q) h1
    exact (w018216.C.w870571 p q).sub_mem (hps x.1) h2
  obtain ⟨T, hT⟩ : ∃ T : (W × w018216.C.w870571 (L := L) (p - a) (q - b)) →ₗ[L]
      w018216.C.w870571 (L := L) p q, ∀ x, (T x : L[X][X]) = w603763 x.1 - w131897 * (x.2 : L[X][X]) :=
    ⟨LinearMap.codRestrict _ (w018216.C.w431820 w131897 w603763 (p - a) (q - b)) hmem, fun x => rfl⟩
  have hpos : 0 < Module.finrank L W := lt_of_le_of_lt (Nat.zero_le _) hW
  have : FiniteDimensional L W := Module.finite_of_finrank_pos hpos
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hle : Module.finrank L (LinearMap.range T) ≤ (p + 1) * (q + 1) := by
    rw [← w018216.v458626 (L := L) p q]
    exact Submodule.finrank_le _
  rw [Module.finrank_prod, w018216.v458626] at hrn
  have w441061 : 0 < Module.finrank L (LinearMap.ker T) := by
    have e : p - a + 1 = p + 1 - a := by omega
    have e' : q - b + 1 = q + 1 - b := by omega
    rw [e, e'] at hrn
    generalize Module.finrank L (LinearMap.ker T) = K at hrn ⊢
    generalize Module.finrank L (LinearMap.range T) = w682062 at hrn hle
    generalize Module.finrank L W = F at hrn hW
    generalize (p + 1) * (q + 1) = X at hle hW
    generalize (p + 1 - a) * (q + 1 - b) = Y at hrn hW
    omega
  have w713276 : LinearMap.ker T ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at w441061
    exact lt_irrefl 0 w441061
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
  rw [LinearMap.mem_ker] at hx
  have hx' : w603763 x.1 - w131897 * (x.2 : L[X][X]) = 0 := by
    have := congrArg Subtype.val hx
    rw [hT] at this
    simpa using this
  refine ⟨x.1, ?_, ⟨x.2, sub_eq_zero.mp hx'⟩⟩
  intro h1
  apply hx0
  have h2 : w131897 * (x.2 : L[X][X]) = 0 := by
    rw [h1, map_zero, zero_sub, neg_eq_zero] at hx'
    exact hx'
  have h3 : (x.2 : L[X][X]) = 0 := (mul_eq_zero.mp h2).resolve_left w186381
  exact Prod.ext h1 (Subtype.ext h3)

namespace C

theorem w464158 {m : ℕ} {w131897 : L[X][X]} (w186381 : w030724 m w131897) (Z : Finset (L × L))
    (w512847 : ∀ z ∈ Z, z ∈ w195482 w131897) (S : Finset L) (hS : ∀ z ∈ Z, z.1 ∈ S) :
    Z.card ≤ S.card * w901615 w131897 := by
  classical
  calc Z.card ≤ w901615 w131897 * (Z.image Prod.fst).card := by
        apply Finset.card_le_mul_card_image
        intro x _
        have : ((Z.filter fun z => z.1 = x).image Prod.snd).card =
            (Z.filter fun z => z.1 = x).card := by
          apply Finset.card_image_of_injOn
          intro w617143 w922698 w020316 hz2 h
          rw [Finset.mem_coe, Finset.mem_filter] at w922698 hz2
          exact Prod.ext (w922698.2.trans hz2.2.symm) h
        rw [← this]
        apply w018216.C.w302540 w186381 x
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter] at hy
        obtain ⟨z, ⟨hz, hzx⟩, rfl⟩ := hy
        subst hzx
        exact w512847 z hz
    _ ≤ w901615 w131897 * S.card := by
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        exact hS z hz
    _ = S.card * w901615 w131897 := Nat.mul_comm _ _

end C

theorem w171972 {m : ℕ} {w131897 : L[X][X]} (w186381 : w030724 m w131897) {p q : ℕ} {G : L[X][X]}
    (hG : G ∈ box p q) (hdvd : ¬ w131897 ∣ G) (Z : Finset (L × L))
    (w512847 : ∀ z ∈ Z, z ∈ w195482 w131897 ∧ z ∈ w195482 G) : Z.card ≤ m ^ 2 * (p + q) := by
  classical
  have w350689 := w186381.2.1
  have ham := w186381.2.2.1
  have hb1 := w186381.2.2.2.1
  have w367314 := w186381.2.2.2.2
  have hm : 1 ≤ m := w350689.trans ham
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    set g := G.coeff 0 with w799495
    have w736210 : G = C g := eq_C_of_natDegree_le_zero hG.2
    have hg : g ≠ 0 := by
      intro h
      apply hdvd
      rw [w736210, h, C_0]
      exact dvd_zero _
    have w192123 : g.natDegree ≤ p := by
      have := hG.1
      rw [w736210] at this
      unfold w166291 at this
      rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective] at this
      exact this
    have h1 := w018216.C.w464158 w186381 Z (fun z hz => (w512847 z hz).1) g.roots.toFinset (by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
      have := (w512847 z hz).2
      change G.evalEval z.1 z.2 = 0 at this
      rw [w736210, evalEval_C] at this
      exact this)
    have h2 : g.roots.toFinset.card ≤ p :=
      ((Multiset.toFinset_card_le _).trans (card_roots' g)).trans w192123
    calc Z.card ≤ _ := h1
      _ ≤ p * m := Nat.mul_le_mul h2 w367314
      _ ≤ m ^ 2 * (p + 0) := by
          rw [add_zero]
          nlinarith [Nat.mul_le_mul_left (p * m) hm]
  · set a := w166291 w131897 with w112074
    set b := w901615 w131897 with w749989
    set n := p * b + a * q with hn
    have hpn : p ≤ n := le_trans (Nat.le_mul_of_pos_right p hb1) (Nat.le_add_right _ _)
    have han : a ≤ n := le_trans (Nat.le_mul_of_pos_right a hq) (Nat.le_add_left _ _)
    obtain ⟨w603763, w565178⟩ : ∃ w603763 : (w018216.C.w870571 (L := L) (n - p) (b - 1) × degreeLT L (n + 1))
        →ₗ[L] L[X][X], ∀ c, w603763 c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) :=
      ⟨w018216.C.w641097 G (n - p) (b - 1) (n + 1), fun c => rfl⟩
    have hps : ∀ c, w603763 c ∈ box n (q + b - 1) := by
      intro c
      rw [w565178]
      have h1 : (c.1 : L[X][X]) * G ∈ box n (q + b - 1) := by
        have := w018216.C.w580702 (w018216.C.w908613.mp c.1.2) hG
        exact w018216.C.w570544 (by omega) (by omega) this
      have h2 : (C (c.2 : L[X]) : L[X][X]) ∈ box n (q + b - 1) := by
        have := w018216.C.w811202 (w018216.C.w428806 c.2.2)
        exact w018216.C.w570544 le_rfl (Nat.zero_le _) this
      exact (w018216.C.w870571 n (q + b - 1)).sub_mem h1 h2
    have w784762 : Module.finrank L (w018216.C.w870571 (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) =
        (n - p + 1) * (b - 1 + 1) + (n + 1) := by
      rw [Module.finrank_prod, w018216.v458626, (Polynomial.degreeLTEquiv L (n + 1)).finrank_eq,
        Module.finrank_fin_fun]
    have hW : (n + 1) * (q + b - 1 + 1) - (n + 1 - a) * (q + b - 1 + 1 - b) <
        Module.finrank L (w018216.C.w870571 (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) := by
      rw [w784762]
      have e1 : q + b - 1 + 1 = q + b := by omega
      have e2 : q + b - b = q := by omega
      have w694113 : b - 1 + 1 = b := by omega
      rw [e1, e2, w694113]
      have hle : (n + 1 - a) * q ≤ (n + 1) * (q + b) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_add_right _ _)
      have ha' : a ≤ n + 1 := by omega
      have hnz : (n : ℤ) = p * b + a * q := by rw [hn]; push_cast; ring
      zify [hle, ha', hpn]
      nlinarith [hnz]
    obtain ⟨c, hc0, hc⟩ := w018216.v739701 (w018216.C.w030724.v915263 w186381) (p := n) (q := q + b - 1) han (by omega) w603763 hps hW
    rw [w565178] at hc
    have hR : (c.2 : L[X]) ≠ 0 := by
      intro w221876
      apply hc0
      have hP : (c.1 : L[X][X]) = 0 := by
        rw [w221876, C_0, sub_zero] at hc
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp w186381.1
        rcases hprime.dvd_or_dvd hc with h | h
        · obtain ⟨S, hS⟩ := h
          by_contra w713276
          have hS0 : S ≠ 0 := by
            rintro rfl
            rw [mul_zero] at hS
            exact w713276 hS
          have := (w018216.C.w908613.mp c.1.2).2
          rw [hS, w018216.C.w573631 (w018216.C.w030724.v915263 w186381) hS0] at this
          omega
        · exact absurd h hdvd
      exact Prod.ext (Subtype.ext (by simpa using hP)) (Subtype.ext (by simpa using w221876))
    have hroots : ∀ z ∈ Z, z.1 ∈ (c.2 : L[X]).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hR, IsRoot.def]
      have h1 := evalEval_dvd z.1 z.2 hc
      have w992678 : w131897.evalEval z.1 z.2 = 0 := (w512847 z hz).1
      have w137131 : G.evalEval z.1 z.2 = 0 := (w512847 z hz).2
      rw [w992678, zero_dvd_iff, evalEval_sub, evalEval_mul, evalEval_C, w137131, mul_zero, zero_sub,
        neg_eq_zero] at h1
      exact h1
    have hcard := w018216.C.w464158 w186381 Z (fun z hz => (w512847 z hz).1) _ hroots
    have hrc : (c.2 : L[X]).roots.toFinset.card ≤ n :=
      ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans
        (w018216.C.w428806 c.2.2)
    calc Z.card ≤ _ := hcard
      _ ≤ n * b := Nat.mul_le_mul_right _ hrc
      _ = p * (b * b) + q * (a * b) := by rw [hn]; ring
      _ ≤ p * (m * m) + q * (m * m) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul w367314 w367314))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul ham w367314))
      _ = m ^ 2 * (p + q) := by ring

namespace C

noncomputable def w462765 (Z : Set (L × L)) : L[X][X] →ₗ[L] (Z → L) where
  toFun G := fun z => G.evalEval z.1.1 z.1.2
  map_add' := by
    intro G H
    funext z
    exact evalEval_add _ _ G H
  map_smul' := by
    intro c G
    funext z
    simp [evalEval_smul]

theorem w693166 (Z : Set (L × L)) (G : L[X][X]) (z : Z) :
    w462765 Z G z = G.evalEval z.1.1 z.1.2 := rfl

noncomputable def w413369 (Z : Set (L × L)) (p q : ℕ) : Submodule L (Z → L) :=
  (w870571 p q).map (w462765 Z)

end C

theorem w534748 {m k : ℕ} {w131897 : L[X][X]} (w186381 : w030724 m w131897) {Z : Set (L × L)}
    (w512847 : Z ⊆ w195482 w131897) (w970999 : Finset (L × L)) (w081952 : (w970999 : Set (L × L)) ⊆ Z)
    (hcard : 2 * m ^ 2 * k < w970999.card) (hk : m ≤ k) :
    (∀ f ∈ C.w413369 Z k k, (∀ z : Z, (z : L × L) ∈ w970999 → f z = 0) → f = 0) ∧
      Module.finrank L (C.w413369 Z k k) = (w166291 w131897 + w901615 w131897) * (k + 1) - w166291 w131897 * w901615 w131897 := by
  classical
  have w476012 : ∀ G : L[X][X], G ∈ box k k → (∀ z ∈ w970999, z ∈ w195482 G) → w131897 ∣ G := by
    intro G hG h0
    by_contra hnd
    have h1 := w018216.w171972 w186381 hG hnd w970999 (fun z hz => ⟨w512847 (w081952 hz), h0 z hz⟩)
    have h2 : w970999.card ≤ 2 * m ^ 2 * k := by
      calc w970999.card ≤ m ^ 2 * (k + k) := h1
        _ = 2 * m ^ 2 * k := by ring
    exact absurd hcard (not_lt.mpr h2)
  have w307406 : ∀ G : L[X][X], w131897 ∣ G → ∀ z ∈ Z, z ∈ w195482 G := by
    intro G hG z hz
    obtain ⟨R, rfl⟩ := hG
    show Polynomial.evalEval z.1 z.2 (w131897 * R) = 0
    have h := w512847 hz
    change w131897.evalEval z.1 z.2 = 0 at h
    rw [evalEval_mul, h, zero_mul]
  refine ⟨?_, ?_⟩
  · intro f hf h0
    obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
    have hd := w476012 G hG (fun z hz => h0 ⟨z, w081952 hz⟩ hz)
    funext z
    exact w307406 G hd z z.2
  · set a := w166291 w131897
    set b := w901615 w131897
    have hak : a ≤ k := w186381.2.2.1.trans hk
    have w051119 : b ≤ k := w186381.2.2.2.2.trans hk
    obtain ⟨T, hT, hrange⟩ : ∃ T : w018216.C.w870571 (L := L) k k →ₗ[L] (Z → L),
        (∀ G, T G = w018216.C.w462765 Z (G : L[X][X])) ∧ LinearMap.range T = w018216.C.w413369 Z k k :=
      ⟨(w018216.C.w462765 Z).comp (w018216.C.w870571 k k).subtype, fun G => rfl, by
        rw [LinearMap.range_comp, Submodule.range_subtype]
        rfl⟩
    have hmem : ∀ R : w018216.C.w870571 (L := L) (k - a) (k - b),
        w131897 * (R : L[X][X]) ∈ w018216.C.w870571 (L := L) k k := by
      intro R
      have := w018216.C.w580702 (p := a) (q := b) ⟨le_rfl, le_rfl⟩ (w018216.C.w908613.mp R.2)
      exact w018216.C.w570544 (by omega) (by omega) this
    obtain ⟨M, hM⟩ : ∃ M : w018216.C.w870571 (L := L) (k - a) (k - b) →ₗ[L]
        w018216.C.w870571 (L := L) k k, ∀ R, (M R : L[X][X]) = w131897 * (R : L[X][X]) :=
      ⟨LinearMap.codRestrict _ (w018216.C.v765438 w131897 (k - a) (k - b)) hmem, fun R => rfl⟩
    have w303935 : Function.Injective M := by
      intro R S h
      have h' : w131897 * (R : L[X][X]) = w131897 * S := by
        rw [← hM, ← hM]
        exact congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel₀ (w018216.C.w030724.v915263 w186381) h')
    have w441061 : LinearMap.range M = LinearMap.ker T := by
      ext G
      constructor
      · rintro ⟨R, rfl⟩
        rw [LinearMap.mem_ker]
        funext z
        rw [hT]
        exact w307406 _ ⟨R, hM R⟩ z z.2
      · intro hG
        rw [LinearMap.mem_ker] at hG
        have hd := w476012 G (w018216.C.w908613.mp G.2) (fun z hz => by
          have := congrFun hG ⟨z, w081952 hz⟩
          rw [hT] at this
          exact this)
        obtain ⟨R, hR, w967377⟩ := w018216.C.w608782 (w018216.C.w030724.v915263 w186381)
          (w018216.C.w908613.mp G.2) hd
        exact ⟨⟨R, hR⟩, Subtype.ext (by rw [hM]; exact w967377.symm)⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrange, ← w441061, LinearMap.finrank_range_of_inj w303935, w018216.v458626, w018216.v458626] at hrn
    have hab : a * b ≤ (a + b) * (k + 1) := Nat.mul_le_mul (Nat.le_add_right a b) (by omega)
    zify [hak, w051119] at hrn
    zify [hab]
    linear_combination hrn

end w018216
